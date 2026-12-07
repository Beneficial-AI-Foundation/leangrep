import Lean.Elab.Command
import CODE.Leangrep.RegexAutomata.Hybrid.Dfa
import CODE.Leangrep.RegexAutomata.Hybrid.Search
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import PROOF.LeangrepProofs.RegexAutomata.Util.Determinize
import PROOF.LeangrepProofs.AhoCorasick.Nfa.Noncontiguous
import PROOF.LeangrepProofs.Memchr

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
* `trans_ok`: a transition of a state that is not a sentinel is the unknown ID (`dfa.unknownId` itself, not any ID with
  the unknown bit: A-51, PR-54), the quit ID of a class of quit bytes, or an ID
  that is not the quit ID (A-48, PR-42) whose state is what `next` gives from the source on some unit of the class
  (the first one the search met: two bytes of a class can differ outside `State.Equiv`); the unit is a byte or an
  end-of-input unit of the last class (`alphabetLen - 1`, the class no byte has: A-50, PR-51);
* `quit_ok`: a quit byte's transition from a state that is not a sentinel is the quit ID (`pushState` sets it, and a
  known transition is never computed again);
* `starts_ok`: every start table entry is `dfa.unknownId` (A-51, PR-54) or an ID of the cache, and one for the
  unanchored (anchored) mode and a `Start` is the start state of that start in that mode;
* `sparses_ok`: the two sparse sets the determinizer takes are valid;
* `saver_ok`: a state waiting to be saved across a clear is a `State.Ok` state that is not the dead state (an
  operation that fails in the middle leaves it; A-50, PR-50);
* `rows_ne_dead`: no row past the three sentinels holds the dead state (`addBuilderState` finds it in the map, so
  `pushState` is never called for it; A-50, PR-50);
* `pad`: the padding entries of every row (`alphabetLen ≤ cls < stride`) are `dfa.unknownId` (they are never
  written: a row is `replicate stride unknownId` and the writes are below `alphabetLen`; A-51, PR-54). -/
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
    c.trans[i * dfa.stride + cls]! = dfa.unknownId ∨
    (c.trans[i * dfa.stride + cls]! = dfa.quitId ∧
      ∃ b : UInt8, dfa.quitset.contains b = true ∧ (dfa.classes.get b).toNat = cls) ∨
    ((c.trans[i * dfa.stride + cls]!).isQuit = false ∧ Cache.IdOk dfa c (c.trans[i * dfa.stride + cls]!) ∧
      ∃ u : Util.Alphabet.Unit, dfa.classes.getByUnit u = cls ∧
        (∀ b, u = .u8 b → dfa.quitset.contains b = false) ∧
        (∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1) ∧
        dfa.getCachedState c (c.trans[i * dfa.stride + cls]!) =
          succState dfa.nfa dfa.config.getMatchKind c.states[i]! u)
  quit_ok : ∀ i, 3 ≤ i → i < c.states.size → ∀ b : UInt8, dfa.quitset.contains b = true →
    c.trans[i * dfa.stride + (dfa.classes.get b).toNat]! = dfa.quitId
  starts_ok : (∀ j ∈ c.starts.toList, j = dfa.unknownId ∨ Cache.IdOk dfa c j) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      c.starts[i]! = dfa.unknownId ∨
        dfa.getCachedState c c.starts[i]! = startState0 dfa.nfa dfa.nfa.startUnanchored st) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      c.starts[Start.len + i]! = dfa.unknownId ∨
        dfa.getCachedState c c.starts[Start.len + i]! = startState0 dfa.nfa dfa.nfa.startAnchored st)
  sparses_ok : c.sparses.set1.Wf dfa.nfa.states.size ∧ c.sparses.set2.Wf dfa.nfa.states.size
  saver_ok : ∀ id st, c.stateSaver = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead
  rows_ne_dead : ∀ i, 3 ≤ i → i < c.states.size → c.states[i]! ≠ State.dead
  pad : ∀ i, i < c.states.size → ∀ cls, dfa.classes.alphabetLen ≤ cls → cls < dfa.stride →
    c.trans[i * dfa.stride + cls]! = dfa.unknownId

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

/-- An ID the cache holds: an entry of the table or the start table, or a value of the map (A-52, PR-55 option B2).
A start-tagged ID that the search is at is always one of these (it came from the table, the start table or the map),
which `Cache.StartTagged` alone does not say; `Lazy.cacheNextState_spec`, `DFA.nextState_spec` and
`DFA.nextEoiState_spec` take it as a hypothesis (`hheld`) and give it back for the ID they return, as does
`DFA.startState_spec`, and `FwdInv.held` and `FwdMid.held` carry it through the loop. -/
def Cache.Held (dfa : DFA) (c : Cache) (j : LazyStateID) : Prop :=
  j ∈ c.trans.toList ∨ j ∈ c.starts.toList ∨ ∃ s, c.statesToId.get? s = some j

/-! ## Definitions for the loop tasks P20.17h to P20.17n (session 334) -/

open Leangrep.RegexAutomata (PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)

/-- What the forward search must answer (the second conjunct of `DFA.trySearchFwd_spec`): the end of a match that
starts where the leftmost matches start (when the search is not `earliest`), and a match exists exactly when one is
returned. -/
def FwdPost (nfa : NFA) (input : Input) (m : Option HalfMatch) : Prop :=
  (input.earliest = false → nfa.HalfSpecH input m) ∧ (m.isSome = true ↔ ∃ pid s e, nfa.InputMatchH input pid s e)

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
start state (`tags`); a start-tagged `sid` is an ID the cache holds (`held`: `Cache.Held`, A-52, PR-55 option B2); `sid` is a row of the cache that is no sentinel (the dead ID is allowed: an always-anchored NFA's start
state can be empty). For a valid unanchored input (only then does `Rep` mean anything): unless the byte at `k` is a
quit byte (the next transition then errors) the state is `Rep` at `k`; and after a match the state is no start
state (`nostart`, for `anch = false` only: session 396, A-50, PR-53 option A; an always-anchored NFA has no prefilter, `FwdIn.hapre`), and, with an unanchored prefix, does not hold the prefix's loop state (the match drops it; a start state holds it: the
jump to the prefilter's next candidate is never taken then, PR-37); and the dead ID means `mat` is already the answer (`dead`, A-56, PR-58). -/
structure FwdInv (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) : Prop where
  cache : Cache.Ok dfa c
  tags : Cache.StartTagged dfa c dfa.UStart
  held : sid.isStart = true → Cache.Held dfa c sid
  prog : c.progress.isSome = true
  id : Cache.IdOk dfa c sid ∧ (3 ≤ sid.asUsizeUntagged / dfa.stride ∨ sid = dfa.deadId)
  rep : input.ValidH ∧ input.anchored = .no →
    (k < input.haystack.size → dfa.quitset.contains input.haystack[k]! = false) →
      ∃ th rs, Rep dfa.nfa input anch k (dfa.getCachedState c sid) mat th rs
  nostart : input.ValidH ∧ input.anchored = .no → anch = false → mat.isSome = true →
    ¬ dfa.UStart (dfa.getCachedState c sid)
  noprefix : input.ValidH ∧ input.anchored = .no → anch = false → mat.isSome = true →
    dfa.nfa.prefixState ∉ (dfa.getCachedState c sid).decode.ids
  /-- The dead ID ends the search with `mat` (its row loops on every byte, a quit byte included, so `rep`'s quit guard does not
  stop the search there): `mat` is already the answer (PR-58, Q-71). -/
  dead : input.ValidH ∧ input.anchored = .no → sid = dfa.deadId → FwdPost dfa.nfa input mat

/-- The state of the loop between the transition at `k` and `fwdAfter`'s action on its tag: `sid` is what the
transition gave (an ID of the cache that is not unknown, and, when start-tagged, one the cache holds: `held`, A-52,
PR-55 option B2), `mat` the match recorded before it. Unless `sid` is the
quit ID: the state is `Rep` at `k + 1` with the match the transition records (the exclusive end `k`), unless the
byte at `k + 1` is a quit byte (and `rep` skips the dead ID: `sid ≠ dfa.deadId`, A-56), and a match or a recorded match means no start state (for `anch = false` only: session 396, A-50, PR-53 option A) and no prefix loop state (as `FwdInv`); `exits` is what `fwdAfter` answers before it reads that byte (A-56, PR-58). -/
structure FwdMid (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) : Prop where
  cache : Cache.Ok dfa c
  tags : Cache.StartTagged dfa c dfa.UStart
  held : sid.isStart = true → Cache.Held dfa c sid
  prog : c.progress.isSome = true
  id : Cache.IdOk dfa c sid ∧ sid.isUnknown = false ∧
    (3 ≤ sid.asUsizeUntagged / dfa.stride ∨ sid = dfa.deadId ∨ sid = dfa.quitId)
  rep : input.ValidH ∧ input.anchored = .no → sid.isQuit = false → sid ≠ dfa.deadId →
    (k + 1 < input.haystack.size → dfa.quitset.contains input.haystack[k + 1]! = false) →
      ∃ th rs, Rep dfa.nfa input anch (k + 1) (dfa.getCachedState c sid)
        (if sid.isMatch then some (HalfMatch.new (dfa.matchPattern c sid 0) k) else mat) th rs
  nostart : input.ValidH ∧ input.anchored = .no → sid.isQuit = false → anch = false →
    (sid.isMatch = true ∨ mat.isSome = true) → ¬ dfa.UStart (dfa.getCachedState c sid)
  noprefix : input.ValidH ∧ input.anchored = .no → sid.isQuit = false → anch = false →
    (sid.isMatch = true ∨ mat.isSome = true) → dfa.nfa.prefixState ∉ (dfa.getCachedState c sid).decode.ids
  /-- What `fwdAfter` answers before it reads the byte at `k + 1` (PR-58, Q-71): `rep` says nothing when that byte is a quit
  byte, and the dead ID, a match ID under `earliest` and a start-tagged ID whose prefilter finds no candidate all end the search
  without reading it, and the jump to a prefilter candidate past the byte needs `Rep` there. Each is the claim of that exit, from
  `FwdInv` at `k` and the transition (`step_dead_post`, `step_match_some`, `step_start_none`, `step_start_jump`), or, when the byte
  is no quit byte, from `rep` (`rep_post_dead`, `rep_post_some`, `jump_none`, `jump_rep_univ`). -/
  exits : input.ValidH ∧ input.anchored = .no → sid.isQuit = false →
    (sid = dfa.deadId → FwdPost dfa.nfa input mat) ∧
    (sid.isMatch = true → ∃ pid s e, dfa.nfa.InputMatchH input pid s e) ∧
    (anch = false → sid.isStart = true → mat = none → ∀ p : Util.Prefilter,
      PrefilterSkipsH p input (dfa.nfa.StartsH input) → p.find input.haystack ⟨k, input.end⟩ = none →
        FwdPost dfa.nfa input none) ∧
    (anch = false → sid.isStart = true → mat = none → ∀ (p : Util.Prefilter) (span : Span) (S2 : State),
      PrefilterSkipsH p input (dfa.nfa.StartsH input) → p.find input.haystack ⟨k, input.end⟩ = some span →
        k < span.start → span.start ≤ input.end →
        ((dfa.nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = dfa.getCachedState c sid) ∨
          S2 = startState0 dfa.nfa dfa.nfa.startUnanchored
            (startOfLB dfa.nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind)) →
        (dfa.nfa.lookSetAny.containsWordUnicode = true →
          (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
          (dfa.nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < span.start →
            input.haystack[span.start - 1]! < 0x80)) →
        ∃ th rs, Rep dfa.nfa input anch span.start S2 none th rs)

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
prefilter meets `PrefilterSkipsH` and stays inside the span (P20.18's `hskip`; `prefilter_find_le`), and there is none
when the NFA is always anchored (`hapre`, P20.18's `hapre`: the loop's `anch` is `dfa.nfa.isAlwaysStartAnchored`; as Rust's
Core, which builds no prefilter for an always-anchored regex; session 396, A-50, PR-53 option A). -/
structure FwdIn (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) : Prop where
  hv : input.ValidH
  hno : input.anchored = .no
  hskip : ∀ p, pre = some p → PrefilterSkipsH p input (dfa.nfa.StartsH input)
  hle : ∀ p, pre = some p → ∀ pos sp, input.start ≤ pos → pos ≤ input.end →
    p.find input.haystack ⟨pos, input.end⟩ = some sp → sp.start ≤ input.end
  hapre : dfa.nfa.isAlwaysStartAnchored = true → pre = none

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
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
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
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.ValidH) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch k State.dead mat th rs) :
    ∀ pid s e, nfa.InputMatchH input pid s e → ∃ r, rs = some r ∧ r ≤ s := by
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
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.ValidH) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch k State.dead mat th rs) : FwdPost nfa input mat := by
  have hacc := rep_dead_acc nfa input anch k mat th rs hsa hanch hv hno hrep
  rcases hrep.record with ⟨hm0, hrs⟩ | ⟨r, p, e0, hm0, hrs, hmr, hlt, _⟩
  · subst hm0
    have hnone : ∀ pid s e, ¬ nfa.InputMatchH input pid s e := by
      intro pid s e h
      obtain ⟨r, hr, _⟩ := hacc pid s e h
      rw [hrs] at hr
      cases hr
    refine ⟨fun _ => by simpa [NFA.HalfSpecH] using hnone, ?_⟩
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
    (hm : mat.isSome = true) : ∃ pid s e, nfa.InputMatchH input pid s e := by
  rcases hrep.record with ⟨hm0, _⟩ | ⟨r, p, e0, _, _, hmr, _⟩
  · subst hm0
    simp at hm
  · exact ⟨p, r, e0, hmr⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.rep_post_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rep_post_some

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17d1: the compiler's facts the lazy DFA reads (PLAN.md P20.17d1, session 381)

`compile_lookSummary`, `compile_size` and `compile_byteSummary`. `Builder.build`'s first loop only calls `NFA.add`, so
for every builder an invariant of the loop (`NfaGood`: every byte range and sparse state's boundaries and every look in
`lookSetAny` are marked in `byteClassSet`, every look state's look is in `lookSetAny`) holds of the NFA `build` gives
(`build_good`); `compile_build` takes any successful `compile` to a `build`. `ByteClassSet.byteClasses` gives byte `b` the
class `cntM set b` (the number of marked bytes below it: `byteClasses_get`), so two bytes of one class have no mark
between them (`unm_of_eq`) and a marked range, line terminator, `\r`, `\n` or word boundary does not separate them
(`NfaGood.byteEquiv`). The word looks' marks come from the nested `while` loop of `LookMatcher.addToByteset`
(`wordRes_marks`). `compile_prefixShape` and `compile_prefixLooks` (P20.17d2) wait for Q-63 (DECISIONS.md PR-48).
No lean-regex file is followed: lean-regex has no byte classes or lazy DFA. -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir



/-- The number of marked bytes below `i` (the byte 255 never counts: `byteClasses` does not read it). -/
def cntM (s : ByteSet) (i : Nat) : Nat :=
  ((List.range i).filter (fun c => decide (c < 255) && s.contains c.toUInt8)).length

theorem cntM_succ (s : ByteSet) (i : Nat) :
    cntM s (i + 1) = cntM s i + if (decide (i < 255) && s.contains i.toUInt8) = true then 1 else 0 := by
  unfold cntM
  rw [List.range_succ, List.filter_append]
  by_cases h : (decide (i < 255) && s.contains i.toUInt8) = true
  · simp [h]
  · simp [h]

theorem cntM_le (s : ByteSet) (i : Nat) : cntM s i ≤ i := by
  induction i with
  | zero => simp [cntM]
  | succ i ih => rw [cntM_succ]; split <;> omega

theorem cntM_mono (s : ByteSet) {i j : Nat} (h : i ≤ j) : cntM s i ≤ cntM s j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · have := ih hij; rw [cntM_succ]; omega
    · obtain rfl : i = j + 1 := by omega
      exact Nat.le_refl _

theorem byteClasses_loop (s : ByteSet) (m : Nat) : ∀ (k : Nat) (st : ByteClasses × UInt8),
    st.1.classes.size = 256 → st.2.toNat = cntM s k → (∀ j, j < k → st.1.classes[j]! = (cntM s j).toUInt8) →
    k + m ≤ 256 →
    let r := forIn (m := Id) (List.range' k m) st (fun b __s =>
          if (decide (b < 255) && s.contains b.toUInt8) = true then
            pure (ForInStep.yield (__s.fst.set b.toUInt8 __s.snd, __s.snd + 1))
          else pure (ForInStep.yield (__s.fst.set b.toUInt8 __s.snd, __s.snd)))
    r.1.classes.size = 256 ∧ (∀ j, j < k + m → r.1.classes[j]! = (cntM s j).toUInt8) := by
  induction m with
  | zero =>
    intro k st h1 h2 h3 _
    simp only [List.range'_zero, List.forIn_nil]
    exact ⟨h1, fun j hj => h3 j (by omega)⟩
  | succ m ih =>
    intro k st h1 h2 h3 hk
    simp only [List.range'_succ, List.forIn_cons]
    have hk' : k < 256 := by omega
    have hcls : st.2 = (cntM s k).toUInt8 := by
      rw [← h2]; exact (UInt8.ofNat_toNat).symm
    have hnb : (k.toUInt8).toNat = k := by simp [Nat.mod_eq_of_lt hk']
    have hset : ∀ cls : UInt8, ((st.1.set k.toUInt8 cls).classes.size = 256) ∧
        (∀ j, j < k + 1 → (st.1.set k.toUInt8 cls).classes[j]! = if j = k then cls else (cntM s j).toUInt8) := by
      intro cls
      refine ⟨?_, fun j hj => ?_⟩
      · simp [ByteClasses.set, ByteArray.size_set!, h1]
      · simp only [ByteClasses.set]
        rw [ByteArray.getElem!_set! _ _ _ _ (by rw [hnb, h1]; exact hk'), hnb]
        by_cases hjk : j = k
        · simp [hjk]
        · have : ¬ (k = j) := fun h => hjk h.symm
          simp only [this, hjk, ite_false]
          exact h3 j (by omega)
    by_cases hc : (decide (k < 255) && s.contains k.toUInt8) = true
    · simp only [hc, ite_true]
      obtain ⟨hs1, hs2⟩ := hset st.2
      have hlt : k < 255 := by simpa using (Bool.and_eq_true_iff.1 hc).1
      have hc2 : st.2.toNat + 1 < 256 := by have := cntM_le s k; omega
      have := ih (k + 1) (st.1.set k.toUInt8 st.2, st.2 + 1) hs1
        (by simp only [UInt8.toNat_add, cntM_succ, hc, ite_true, h2]; simp; omega)
        (fun j hj => by rw [hs2 j hj]; split <;> simp_all) (by omega)
      rw [show k + (m + 1) = k + 1 + m by omega]; exact this
    · simp only [hc]
      obtain ⟨hs1, hs2⟩ := hset st.2
      have := ih (k + 1) (st.1.set k.toUInt8 st.2, st.2) hs1
        (by simp only [cntM_succ, hc, h2]; simp)
        (fun j hj => by rw [hs2 j hj]; split <;> simp_all) (by omega)
      rw [show k + (m + 1) = k + 1 + m by omega]; exact this

theorem byteClasses_get (self : ByteClassSet) (b : UInt8) :
    self.byteClasses.get b = (cntM self.set b.toNat).toUInt8 := by
  have key := byteClasses_loop self.set 256 0 (ByteClasses.empty, 0) (by show (Array.replicate 256 (0 : UInt8)).size = 256; simp) (by simp [cntM])
    (fun j hj => by omega) (by omega)
  unfold ByteClassSet.byteClasses
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run]
  simp only [ByteClasses.get]
  have := key.2 b.toNat (by have := b.toNat_lt; omega)
  exact this


theorem sparse_matchesByte_congr (s : SparseTransitions) (a b : UInt8)
    (h : ∀ t ∈ s.transitions.toList, (t.start > a ↔ t.start > b) ∧ t.matchesByte a = t.matchesByte b) :
    s.matchesByte a = s.matchesByte b := by
  unfold SparseTransitions.matchesByte
  simp only [Id.run, ← Array.forIn_toList]
  have key : ∀ L : List Transition, (∀ t ∈ L, (t.start > a ↔ t.start > b) ∧ t.matchesByte a = t.matchesByte b) →
      forIn (m := Id) L ((none : Option (Option StateID)), ()) (fun t __s =>
          if t.start > a then pure (ForInStep.done (some none, ()))
          else if t.matchesByte a = true then pure (ForInStep.done (some (some t.next), ()))
            else pure (ForInStep.yield (none, ()))) =
      forIn (m := Id) L ((none : Option (Option StateID)), ()) (fun t __s =>
          if t.start > b then pure (ForInStep.done (some none, ()))
          else if t.matchesByte b = true then pure (ForInStep.done (some (some t.next), ()))
            else pure (ForInStep.yield (none, ()))) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons t l ih =>
      intro hL
      obtain ⟨h1, h2⟩ := hL t (List.mem_cons_self)
      have ih' := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
      simp only [List.forIn_cons]
      by_cases c1 : t.start > a
      · have c2 : t.start > b := h1.1 c1
        simp [c1, c2]
      · have c2 : ¬ t.start > b := fun x => c1 (h1.2 x)
        by_cases c3 : t.matchesByte b = true
        · simp [c1, c2, c3, h2]
        · simp [c1, c2, c3, h2, ih']
  rw [key _ h]


def BcMk (b : ByteClassSet) (i : Nat) : Prop := b.set.toNat.testBit i = true
def BcSub (b b' : ByteClassSet) : Prop := ∀ i, BcMk b i → BcMk b' i

theorem bcMk_setRange (b : ByteClassSet) (s e : UInt8) (i : Nat) :
    BcMk (b.setRange s e) i ↔ BcMk b i ∨ (0 < s.toNat ∧ i = s.toNat - 1) ∨ i = e.toNat := by
  unfold ByteClassSet.setRange BcMk
  by_cases h : s > 0
  · have h' : 0 < s.toNat := UInt8.lt_iff_toNat_lt.1 h
    have hs : (s - 1).toNat = s.toNat - 1 := by rw [UInt8.toNat_sub_of_le] <;> simp [UInt8.le_iff_toNat_le] <;> omega
    simp only [h, ite_true, ByteSet.testBit_add, Bool.or_eq_true, decide_eq_true_eq, hs]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h', h1.symm⟩)
      · exact Or.inr (Or.inr h1.symm)
    · rintro (h1 | ⟨_, h1⟩ | h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1.symm)
      · exact Or.inr h1.symm
  · have h' : ¬ 0 < s.toNat := fun x => h (UInt8.lt_iff_toNat_lt.2 x)
    simp only [h, ite_false, ByteSet.testBit_add, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1.symm)
    · rintro (h1 | ⟨h1, _⟩ | h1)
      · exact Or.inl h1
      · exact absurd h1 h'
      · exact Or.inr h1.symm

theorem BcSub.refl (b : ByteClassSet) : BcSub b b := fun _ h => h
theorem BcSub.trans {a b c : ByteClassSet} (h1 : BcSub a b) (h2 : BcSub b c) : BcSub a c := fun i h => h2 i (h1 i h)
theorem BcSub.setRange (b : ByteClassSet) (s e : UInt8) : BcSub b (b.setRange s e) :=
  fun i h => (bcMk_setRange b s e i).2 (Or.inl h)

/-- A `while` loop in `Id` whose body yields only to a state of smaller measure. -/
theorem loopId_inv {β : Type} (f : _root_.Unit → β → Id (ForInStep β)) (I : β → Prop) (Q : β → Prop) (μ : β → Nat)
    (hy : ∀ b b', I b → f () b = ForInStep.yield b' → I b' ∧ μ b' < μ b)
    (hd : ∀ b b', I b → f () b = ForInStep.done b' → Q b') :
    ∀ (n : Nat) (b : β), μ b = n → I b → Q (forIn (m := Id) Lean.Loop.mk b f) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b hn hI
    simp only [ForIn.forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail]
    cases hfb : f () b with
    | done b' =>
      simp only [bind, pure]
      exact hd b b' hI hfb
    | yield b' =>
      simp only [bind]
      obtain ⟨h1, h2⟩ := hy b b' hI hfb
      exact ih (μ b') (by omega) b' rfl h1

/-- The word looks' inner loop: the end of the run of bytes that are word bytes like `b1`. -/
theorem word_inner (b1 : Nat) (hb1 : b1 ≤ 255) :
    let r : Nat := forIn (m := Id) Lean.Loop.mk (b1 + 1) (fun (_ : _root_.Unit) (__s_1 : Nat) =>
      if (decide (__s_1 ≤ 255) &&
          RegexSyntax.isWordByte b1.toUInt8 == RegexSyntax.isWordByte __s_1.toUInt8) = true then
        (pure (ForInStep.yield (__s_1 + 1)) : Id (ForInStep Nat))
      else pure (ForInStep.done __s_1))
    b1 < r ∧ r ≤ 256 ∧ (∀ c, b1 ≤ c → c < r → RegexSyntax.isWordByte c.toUInt8 = RegexSyntax.isWordByte b1.toUInt8) ∧
      (r = 256 ∨ RegexSyntax.isWordByte b1.toUInt8 ≠ RegexSyntax.isWordByte r.toUInt8) := by
  intro r
  refine loopId_inv _ (fun b2 => b1 < b2 ∧ b2 ≤ 256 ∧
      ∀ c, b1 ≤ c → c < b2 → RegexSyntax.isWordByte c.toUInt8 = RegexSyntax.isWordByte b1.toUInt8)
    (fun r => b1 < r ∧ r ≤ 256 ∧ (∀ c, b1 ≤ c → c < r → RegexSyntax.isWordByte c.toUInt8 = RegexSyntax.isWordByte b1.toUInt8) ∧
      (r = 256 ∨ RegexSyntax.isWordByte b1.toUInt8 ≠ RegexSyntax.isWordByte r.toUInt8))
    (fun b2 => 256 - b2) ?_ ?_ (256 - (b1 + 1)) (b1 + 1) rfl
    ⟨by omega, by omega, fun c h1 h2 => by have : c = b1 := by omega
                                           subst this; rfl⟩
  · intro b2 b2' hI hf
    by_cases hc : (decide (b2 ≤ 255) &&
          RegexSyntax.isWordByte b1.toUInt8 == RegexSyntax.isWordByte b2.toUInt8) = true
    · simp only [hc, ite_true] at hf
      cases hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨h1, h2, h3⟩ := hI
      refine ⟨⟨by omega, by omega, fun c hc1 hc2 => ?_⟩, by omega⟩
      by_cases hcb : c < b2
      · exact h3 c hc1 hcb
      · have : c = b2 := by omega
        subst this; exact hc.2.symm
    · simp [hc] at hf
  · intro b2 b2' hI hf
    by_cases hc : (decide (b2 ≤ 255) &&
          RegexSyntax.isWordByte b1.toUInt8 == RegexSyntax.isWordByte b2.toUInt8) = true
    · simp [hc] at hf
    · simp only [hc] at hf
      cases hf
      obtain ⟨h1, h2, h3⟩ := hI
      refine ⟨h1, h2, h3, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      by_cases h255 : b2 ≤ 255
      · exact Or.inr (fun h => hc ⟨h255, h⟩)
      · exact Or.inl (by omega)

def wordSet (set : ByteClassSet) : ByteClassSet := Id.run do
    let iswb (b : Nat) : Bool := RegexSyntax.isWordByte b.toUInt8
    let mut set := set
    let mut b1 := 0
    while b1 ≤ 255 do
      let mut b2 := b1 + 1
      while b2 ≤ 255 && iswb b1 == iswb b2 do
        b2 := b2 + 1
      set := set.setRange b1.toUInt8 (b2 - 1).toUInt8
      b1 := b2
    return set

/-- The outer loop of `wordSet`: the set and the next byte to start a run from. -/
def wordRes (set : ByteClassSet) : ByteClassSet × Nat :=
  forIn (m := Id) Lean.Loop.mk (set, 0) (fun (_ : _root_.Unit) (__s : ByteClassSet × Nat) =>
    if __s.snd ≤ 255 then do
      let __s_1 ← forIn (m := Id) Lean.Loop.mk (__s.snd + 1) (fun (_ : _root_.Unit) (__s_1 : Nat) =>
        if (decide (__s_1 ≤ 255) &&
            RegexSyntax.isWordByte __s.snd.toUInt8 == RegexSyntax.isWordByte __s_1.toUInt8) = true then
          (pure (ForInStep.yield (__s_1 + 1)) : Id (ForInStep Nat))
        else pure (ForInStep.done __s_1))
      pure (ForInStep.yield (__s.fst.setRange __s.snd.toUInt8 (__s_1 - 1).toUInt8, __s_1))
    else pure (ForInStep.done (__s.fst, __s.snd)))

theorem wordSet_eq (set : ByteClassSet) : wordSet set = (wordRes set).1 := rfl

theorem wordRes_marks (set : ByteClassSet) : BcSub set (wordRes set).1 ∧
    ∀ c, c < 255 → RegexSyntax.isWordByte c.toUInt8 ≠ RegexSyntax.isWordByte (c + 1).toUInt8 →
      BcMk (wordRes set).1 c := by
  have := loopId_inv (fun (_ : _root_.Unit) (__s : ByteClassSet × Nat) =>
    if __s.snd ≤ 255 then do
      let __s_1 ← forIn (m := Id) Lean.Loop.mk (__s.snd + 1) (fun (_ : _root_.Unit) (__s_1 : Nat) =>
        if (decide (__s_1 ≤ 255) &&
            RegexSyntax.isWordByte __s.snd.toUInt8 == RegexSyntax.isWordByte __s_1.toUInt8) = true then
          (pure (ForInStep.yield (__s_1 + 1)) : Id (ForInStep Nat))
        else pure (ForInStep.done __s_1))
      pure (ForInStep.yield (__s.fst.setRange __s.snd.toUInt8 (__s_1 - 1).toUInt8, __s_1))
    else pure (ForInStep.done (__s.fst, __s.snd)))
    (fun st => BcSub set st.1 ∧ st.2 ≤ 256 ∧ ∀ c, c < 255 → c + 1 ≤ st.2 →
      RegexSyntax.isWordByte c.toUInt8 ≠ RegexSyntax.isWordByte (c + 1).toUInt8 → BcMk st.1 c)
    (fun st => BcSub set st.1 ∧ ∀ c, c < 255 →
      RegexSyntax.isWordByte c.toUInt8 ≠ RegexSyntax.isWordByte (c + 1).toUInt8 → BcMk st.1 c)
    (fun st => 256 - st.2) ?_ ?_ (256 - 0) (set, 0) rfl ⟨BcSub.refl _, by simp, fun c _ h => by omega⟩
  · exact this
  · rintro ⟨s1, b1⟩ ⟨s2, b2⟩ ⟨hsub, hb, hmk⟩ hf
    by_cases h255 : b1 ≤ 255
    · simp only [h255, ite_true] at hf
      have hr := word_inner b1 h255
      dsimp only at hr
      obtain ⟨r, hrr⟩ : ∃ r : Nat, (forIn (m := Id) Lean.Loop.mk (b1 + 1) (fun (_ : _root_.Unit) (__s_1 : Nat) =>
        if (decide (__s_1 ≤ 255) &&
            RegexSyntax.isWordByte b1.toUInt8 == RegexSyntax.isWordByte __s_1.toUInt8) = true then
          (pure (ForInStep.yield (__s_1 + 1)) : Id (ForInStep Nat))
        else pure (ForInStep.done __s_1))) = r := ⟨_, rfl⟩
      rw [hrr] at hr hf
      obtain ⟨hr1, hr2, hr3, -⟩ := hr
      have hf' : (ForInStep.yield (s1.setRange b1.toUInt8 (r - 1).toUInt8, r) : ForInStep (ByteClassSet × Nat)) =
          ForInStep.yield (s2, b2) := hf
      simp only [ForInStep.yield.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      simp only at hsub hb hmk ⊢
      refine ⟨⟨hsub.trans (BcSub.setRange _ _ _), hr2, fun c hc255 hc1 hne => ?_⟩, by omega⟩
      by_cases hcb : c + 1 ≤ b1
      · exact (BcSub.setRange _ _ _) c (hmk c hc255 hcb hne)
      · by_cases hcr : c + 1 < r
        · exact absurd ((hr3 (c + 1) (by omega) hcr).trans (hr3 c (by omega) (by omega)).symm) (fun h => hne h.symm)
        · have hcr' : c = r - 1 := by omega
          rw [bcMk_setRange]
          right; right
          have : (r - 1).toUInt8.toNat = r - 1 := by simp [Nat.mod_eq_of_lt (show r - 1 < 256 by omega)]
          omega
    · simp [h255] at hf
  · rintro ⟨s1, b1⟩ ⟨s2, b2⟩ ⟨hsub, hb, hmk⟩ hf
    by_cases h255 : b1 ≤ 255
    · simp [h255] at hf
    · simp only [h255, ite_false] at hf
      have hf' : (ForInStep.done (s1, b1) : ForInStep (ByteClassSet × Nat)) = ForInStep.done (s2, b2) := hf
      simp only [ForInStep.done.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      exact ⟨hsub, fun c hc hne => hmk c hc (by omega) hne⟩

def BcRng (b : ByteClassSet) (s e : UInt8) : Prop := (0 < s.toNat → BcMk b (s.toNat - 1)) ∧ BcMk b e.toNat

theorem BcRng.mono {b b' : ByteClassSet} {s e : UInt8} (h : BcSub b b') (r : BcRng b s e) : BcRng b' s e :=
  ⟨fun h0 => h _ (r.1 h0), h _ r.2⟩

theorem rngMk_setRange (b : ByteClassSet) (s e : UInt8) : BcRng (b.setRange s e) s e :=
  ⟨fun h0 => (bcMk_setRange b s e _).2 (Or.inr (Or.inl ⟨h0, rfl⟩)), (bcMk_setRange b s e _).2 (Or.inr (Or.inr rfl))⟩

/-- What `addToByteset` marks for a look: the boundaries `ByteEquiv` reads. -/
def LookMarks (lm : LookMatcher) (b : ByteClassSet) : Look → Prop
  | .start | .end => True
  | .startLF | .endLF => BcRng b lm.getLineTerminator lm.getLineTerminator
  | .startCRLF | .endCRLF => BcRng b '\r'.toUInt8 '\r'.toUInt8 ∧ BcRng b '\n'.toUInt8 '\n'.toUInt8
  | _ => ∀ c, c < 255 → RegexSyntax.isWordByte c.toUInt8 ≠ RegexSyntax.isWordByte (c + 1).toUInt8 → BcMk b c

theorem LookMarks.mono {lm : LookMatcher} {b b' : ByteClassSet} (h : BcSub b b') {l : Look}
    (hl : LookMarks lm b l) : LookMarks lm b' l := by
  cases l <;> simp only [LookMarks] at hl ⊢
  all_goals first
    | trivial
    | exact hl.mono h
    | exact ⟨hl.1.mono h, hl.2.mono h⟩
    | exact fun c h1 h2 => h _ (hl c h1 h2)

theorem addToByteset_marks (lm : LookMatcher) (l : Look) (b : ByteClassSet) :
    BcSub b (lm.addToByteset l b) ∧ LookMarks lm (lm.addToByteset l b) l := by
  cases l
  · exact ⟨BcSub.refl _, trivial⟩
  · exact ⟨BcSub.refl _, trivial⟩
  · exact ⟨BcSub.setRange _ _ _, rngMk_setRange _ _ _⟩
  · exact ⟨BcSub.setRange _ _ _, rngMk_setRange _ _ _⟩
  · exact ⟨(BcSub.setRange _ _ _).trans (BcSub.setRange _ _ _),
        (rngMk_setRange _ _ _).mono (BcSub.setRange _ _ _), rngMk_setRange _ _ _⟩
  · exact ⟨(BcSub.setRange _ _ _).trans (BcSub.setRange _ _ _),
        (rngMk_setRange _ _ _).mono (BcSub.setRange _ _ _), rngMk_setRange _ _ _⟩
  all_goals exact ⟨(wordRes_marks b).1, (wordRes_marks b).2⟩


theorem u32_or_and_distrib (b r r' : UInt32) : (b ||| r) &&& r' = (b &&& r') ||| (r &&& r') := by
  apply UInt32.toNat_inj.1
  simp only [UInt32.toNat_and, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit b.toNat i <;> cases Nat.testBit r.toNat i <;> cases Nat.testBit r'.toNat i <;> rfl

theorem u32_and_or_self (x b : UInt32) : (x &&& b) ||| b = b := by
  apply UInt32.toNat_inj.1
  simp only [UInt32.toNat_and, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit x.toNat i <;> cases Nat.testBit b.toNat i <;> rfl

theorem asRepr_ne_zero (l : Look) : l.asRepr ≠ 0 := by cases l <;> decide

theorem contains_insert (s : LookSet) (l l' : Look) :
    (s.insert l).contains l' = (s.contains l' || decide (l' = l)) := by
  unfold LookSet.contains LookSet.insert
  rw [u32_or_and_distrib]
  by_cases hll : l' = l
  · subst hll
    rw [UInt32.and_self, u32_and_or_self]
    simp [asRepr_ne_zero]
  · have h0 : l.asRepr &&& l'.asRepr = 0 := by
      cases l <;> cases l' <;> first | exact absurd rfl hll | decide
    rw [h0]
    simp [hll]

theorem contains_insert_self (s : LookSet) (l : Look) : (s.insert l).contains l = true := by
  simp [contains_insert]

theorem contains_insert_mono (s : LookSet) (l l' : Look) (h : s.contains l' = true) :
    (s.insert l).contains l' = true := by
  simp [contains_insert, h]


/-- What `NFA.add` marks in `byteClassSet` for a state: the boundaries of its byte ranges. -/
def StMarks (b : ByteClassSet) : Nfa.Thompson.State → Prop
  | .byteRange t => BcRng b t.start t.end
  | .sparse s => ∀ t ∈ s.transitions.toList, BcRng b t.start t.end
  | _ => True

/-- The invariant of `Builder.build`'s first loop (for the facts of P20.17d): the look matcher is `lm`, every byte range
and sparse state's boundaries are marked, every look state's look is in `lookSetAny`, and every look in `lookSetAny` has
its marks. -/
structure NfaGood (lm : LookMatcher) (nfa : NFA) : Prop where
  lm_eq : nfa.lookMatcher = lm
  marks : ∀ i (h : i < nfa.states.size), StMarks nfa.byteClassSet nfa.states[i]
  looks : ∀ (q : Nat) (l : Look) (n : StateID), nfa.states[q]? = some (Nfa.Thompson.State.look l n) → nfa.lookSetAny.contains l = true
  lsa : ∀ l, nfa.lookSetAny.contains l = true → LookMarks lm nfa.byteClassSet l

theorem StMarks.mono {b b' : ByteClassSet} (h : BcSub b b') {st : Nfa.Thompson.State} (hs : StMarks b st) :
    StMarks b' st := by
  cases st <;> simp only [StMarks] at hs ⊢
  · exact hs.mono h
  · exact fun t ht => (hs t ht).mono h

theorem NfaGood.update {lm : LookMatcher} {nfa : NFA} (hg : NfaGood lm nfa) (st : Nfa.Thompson.State)
    (bcs' : ByteClassSet) (lsa' : LookSet) (hc : Bool)
    (c1 : BcSub nfa.byteClassSet bcs') (c2 : StMarks bcs' st)
    (c3 : ∀ l n, st = Nfa.Thompson.State.look l n → lsa'.contains l = true)
    (c4 : ∀ l', nfa.lookSetAny.contains l' = true → lsa'.contains l' = true)
    (c5 : ∀ l', lsa'.contains l' = true → nfa.lookSetAny.contains l' = true ∨ LookMarks lm bcs' l') :
    NfaGood lm { nfa with byteClassSet := bcs', lookSetAny := lsa', hasCapture := hc, states := nfa.states.push st } := by
  refine ⟨hg.lm_eq, fun i hi => ?_, fun q l n hq => ?_, fun l hl => ?_⟩
  · simp only [Array.size_push] at hi
    by_cases hlt : i < nfa.states.size
    · simp only [Array.getElem_push_lt hlt]
      exact (hg.marks i hlt).mono c1
    · have : i = nfa.states.size := by omega
      subst this
      simp only [Array.getElem_push_eq]
      exact c2
  · simp only [Array.getElem?_push] at hq
    by_cases hlt : q = nfa.states.size
    · simp only [hlt, ite_true, Option.some.injEq] at hq
      exact c3 l n hq
    · simp only [hlt, ite_false] at hq
      exact c4 l (hg.looks q l n hq)
  · rcases c5 l hl with h | h
    · exact (hg.lsa l h).mono c1
    · exact h

theorem sparse_foldl_marks (l : List Nfa.Thompson.Transition) (acc : ByteClassSet) :
    BcSub acc (l.foldl (fun (a : ByteClassSet) (t : Nfa.Thompson.Transition) => a.setRange t.start t.end) acc) ∧
    ∀ t ∈ l, BcRng (l.foldl (fun (a : ByteClassSet) (t : Nfa.Thompson.Transition) => a.setRange t.start t.end) acc)
      t.start t.end := by
  induction l generalizing acc with
  | nil => exact ⟨BcSub.refl _, fun t ht => by simp at ht⟩
  | cons t l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (acc.setRange t.start t.end)
    refine ⟨(BcSub.setRange _ _ _).trans h1, fun t' ht' => ?_⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact (rngMk_setRange acc _ _).mono h1
    · exact h2 t' ht'

theorem NfaGood.add {lm : LookMatcher} {nfa : NFA} (hg : NfaGood lm nfa) (st : Nfa.Thompson.State) :
    NfaGood lm (nfa.add st).1 := by
  have hlm := hg.lm_eq
  unfold NFA.add
  cases st with
  | byteRange t =>
    exact hg.update _ _ _ _ (BcSub.setRange _ _ _) (rngMk_setRange _ _ _) (by intros; contradiction)
      (fun _ h => h) (fun _ h => Or.inl h)
  | sparse s =>
    simp only [← Array.foldl_toList]
    obtain ⟨h1, h2⟩ := sparse_foldl_marks s.transitions.toList nfa.byteClassSet
    exact hg.update _ _ _ _ h1 h2 (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)
  | look lk n =>
    subst hlm
    obtain ⟨h1, h2⟩ := addToByteset_marks nfa.lookMatcher lk nfa.byteClassSet
    refine hg.update (Nfa.Thompson.State.look lk n) (nfa.lookMatcher.addToByteset lk nfa.byteClassSet)
      (nfa.lookSetAny.insert lk) _ h1
      (by simp only [StMarks]) (fun l n' h => by cases h; exact contains_insert_self _ _)
      (fun l' h => contains_insert_mono _ _ _ h) (fun l' h => ?_)
    rw [contains_insert] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · subst h; exact Or.inr h2
  | union alts => exact hg.update _ _ _ _ (BcSub.refl _) trivial (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)
  | binaryUnion a b => exact hg.update _ _ _ _ (BcSub.refl _) trivial (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)
  | capture next pid g slot => exact hg.update _ _ _ _ (BcSub.refl _) trivial (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)
  | fail => exact hg.update _ _ _ _ (BcSub.refl _) trivial (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)
  | «match» pid => exact hg.update _ _ _ _ (BcSub.refl _) trivial (by intros; contradiction) (fun _ h => h) (fun _ h => Or.inl h)

theorem NfaGood.remap {lm : LookMatcher} {nfa : NFA} (hg : NfaGood lm nfa) (m : Array StateID) :
    NfaGood lm (nfa.remap m) := by
  refine ⟨hg.lm_eq, fun i hi => ?_, fun q l n hq => ?_, fun l hl => hg.lsa l hl⟩
  · have hi' : i < nfa.states.size := by simpa [NFA.remap] using hi
    have := hg.marks i hi'
    have e : (nfa.remap m).states[i] = nfa.states[i].remap m := by simp [NFA.remap]
    show StMarks nfa.byteClassSet (nfa.remap m).states[i]
    rw [e]
    revert this
    generalize nfa.states[i] = st
    cases st <;> simp only [StMarks, Nfa.Thompson.State.remap]
    · exact id
    · intro h t ht
      simp only [Array.toList_map, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      exact h t0 ht0
    all_goals (intro _; trivial)
  · simp only [NFA.remap, Array.getElem?_map] at hq
    cases hs : nfa.states[q]? with
    | none => simp [hs] at hq
    | some st =>
      rw [hs] at hq
      cases st <;> simp [Nfa.Thompson.State.remap] at hq
      rename_i l0 n0
      exact hg.looks q l n0 (by rw [hs, hq.1])

/-- The loop invariant in `build_good`: the NFA of the state is `NfaGood`, and has at most one state for each builder
state handled so far. -/
def BuildInv (lm : LookMatcher) (i : Nat) (a : NFA × Array (Nat × StateID) × Array StateID) : Prop :=
  NfaGood lm a.1 ∧ a.1.states.size ≤ i

theorem BuildInv.add {lm : LookMatcher} {i : Nat} {nfa : NFA} {em : Array (Nat × StateID)} {rm : Array StateID}
    (h : BuildInv lm i (nfa, em, rm)) (ps : Nfa.Thompson.State) {em' : Array (Nat × StateID)} {rm' : Array StateID} :
    BuildInv lm (i + 1) ((nfa.add ps).1, em', rm') := by
  refine ⟨h.1.add ps, ?_⟩
  obtain ⟨b, l, c, h1, -⟩ := Nfa.Thompson.Builder.nfa_add_spec nfa ps
  simp only [h1, Array.size_push]
  have := h.2
  simp only at this
  omega

theorem BuildInv.keep {lm : LookMatcher} {i : Nat} {nfa : NFA} {em : Array (Nat × StateID)} {rm : Array StateID}
    (h : BuildInv lm i (nfa, em, rm)) {em' : Array (Nat × StateID)} {rm' : Array StateID} :
    BuildInv lm (i + 1) (nfa, em', rm') := ⟨h.1, by have := h.2; simp only at this ⊢; omega⟩

theorem build_good (b : Nfa.Thompson.Builder) (a u : StateID) (nfa : NFA) (h : b.build a u = .ok nfa) :
    nfa.states.size ≤ b.states.size ∧ NfaGood b.lookMatcher nfa := by
  unfold Nfa.Thompson.Builder.build at h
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
          obtain ⟨gi, hn'⟩ := Nfa.Thompson.Builder.setCaptures_form hn
          have hn1 : n.states = #[] := by rw [hn']; rfl
          have hn2 : n.lookMatcher = b.lookMatcher := by rw [hn']; rfl
          have hn3 : n.lookSetAny = LookSet.empty := by rw [hn']; rfl
          have hn0 : BuildInv b.lookMatcher 0 (n, #[], Array.replicate b.states.size StateID.ZERO) := by
            refine ⟨⟨hn2, fun i hi => ?_, fun q l n' hq => ?_, fun l hl => ?_⟩, by simp [hn1]⟩
            · simp only [hn1] at hi; simp at hi
            · simp only [hn1] at hq; simp at hq
            · simp only [hn3, LookSet.contains_empty] at hl; simp at hl
          have L1v : BuildInv b.lookMatcher b.states.size v := by
            refine Nfa.Thompson.Builder.forIn'_range_inv b.states.size _ (fun i a => BuildInv b.lookMatcher i a) ?_ _ _ hn0 hv
            intro i hi s hP
            obtain ⟨nfa1, em, rm⟩ := s
            simp only []
            split
            all_goals (try split)
            all_goals (try split)
            all_goals (try split)
            all_goals first | exact ⟨_, rfl, hP.add _⟩ | exact ⟨_, rfl, hP.keep⟩
          obtain ⟨bc, he, ls, hI⟩ := Nfa.Thompson.Builder.intoNfa_form (v.fst.remap v2.fst)
          have hg := L1v.1.remap v2.fst
          subst h
          rw [hI]
          refine ⟨?_, hg.lm_eq, hg.marks, hg.looks, hg.lsa⟩
          have := L1v.2
          simpa [NFA.remap] using this
    · cases h

/-- A compile that succeeds ends in a `build` (for every configuration: `compile_ok_decomp` assumes a forward one). -/
theorem compile_build (comp : Compiler) (hirs : Array RegexSyntax.Hir) (nfa : NFA)
    (hok : comp.compile hirs = .ok nfa) :
    ∃ (b : Nfa.Thompson.Builder) (a u : StateID), b.build a u = .ok nfa := by
  rw [Compiler.compile_eq] at hok
  by_cases h1 : hirs.size > PatternID.LIMIT
  · simp only [h1, ↓reduceIte] at hok; cases hok
  · by_cases h2 : (comp.config.getReverse && comp.config.getWhichCaptures.isAny) = true
    · simp only [h1, h2, ↓reduceIte] at hok; cases hok
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨s', hs'⟩ := Compiler.run'_ok hok
      rw [Compiler.bind_ok] at hs'
      obtain ⟨_, s1, h1, h2⟩ := hs'
      rw [Compiler.bind_ok] at h2
      obtain ⟨⟨a, u⟩, s2, h3, h4⟩ := h2
      refine ⟨s2, a, u, ?_⟩
      simp only [Nfa.Thompson.Builder.buildM] at h4
      cases hb : s2.build a u with
      | error e => rw [hb] at h4; cases h4
      | ok n => rw [hb] at h4; injection h4 with h4; injection h4 with h4 _; rw [h4]

/-- No byte between `a` and `b` (either way round) is marked. -/
def BcUnm (bcs : ByteClassSet) (a b : Nat) : Prop :=
  (∀ c, a ≤ c → c < b → ¬ BcMk bcs c) ∧ (∀ c, b ≤ c → c < a → ¬ BcMk bcs c)

theorem unm_of_le (bcs : ByteClassSet) (a b : UInt8)
    (h : bcs.byteClasses.get a = bcs.byteClasses.get b) : ∀ c, a.toNat ≤ c → c < b.toNat → ¬ BcMk bcs c := by
  intro c hc1 hc2 hm
  rw [byteClasses_get, byteClasses_get] at h
  have ha := cntM_le bcs.set a.toNat
  have hb := cntM_le bcs.set b.toNat
  have ha' := a.toNat_lt
  have hb' := b.toNat_lt
  have h2 := congrArg UInt8.toNat h
  simp [Nat.toUInt8] at h2
  have h3 : cntM bcs.set a.toNat = cntM bcs.set b.toNat := by omega
  have hc3 : c < 255 := by omega
  have hmc : bcs.set.contains c.toUInt8 = true := by
    rw [ByteSet.contains_eq]
    have : c.toUInt8.toNat = c := by simp [Nat.mod_eq_of_lt (show c < 256 by omega)]
    rw [this]; exact hm
  have h4 := cntM_succ bcs.set c
  have h5 : (decide (c < 255) && bcs.set.contains c.toUInt8) = true := by simp [hc3, hmc]
  simp only [h5, ↓reduceIte] at h4
  have h6 := cntM_mono bcs.set hc1
  have h7 := cntM_mono bcs.set (show c + 1 ≤ b.toNat by omega)
  omega

theorem unm_of_eq (bcs : ByteClassSet) (a b : UInt8) (h : bcs.byteClasses.get a = bcs.byteClasses.get b) :
    BcUnm bcs a.toNat b.toNat :=
  ⟨fun c h1 h2 => by
    by_cases hab : a.toNat ≤ b.toNat
    · exact unm_of_le bcs a b h c h1 h2
    · omega,
   fun c h1 h2 => by
    by_cases hba : b.toNat ≤ a.toNat
    · exact unm_of_le bcs b a h.symm c h1 h2
    · omega⟩

/-- A marked range does not separate two bytes with no mark between them. -/
theorem rngMk_iff (bcs : ByteClassSet) (s e a b : UInt8) (hr : BcRng bcs s e) (hu : BcUnm bcs a.toNat b.toNat) :
    ((s.toNat ≤ a.toNat ∧ a.toNat ≤ e.toNat) ↔ (s.toNat ≤ b.toNat ∧ b.toNat ≤ e.toNat)) ∧
    (s.toNat > a.toNat ↔ s.toNat > b.toNat) := by
  obtain ⟨h1, h2⟩ := hu
  have f3 : ¬ (a.toNat ≤ e.toNat ∧ e.toNat < b.toNat) := fun h => h1 _ h.1 h.2 hr.2
  have f4 : ¬ (b.toNat ≤ e.toNat ∧ e.toNat < a.toNat) := fun h => h2 _ h.1 h.2 hr.2
  by_cases hs : 0 < s.toNat
  · have m := hr.1 hs
    have f1 : ¬ (a.toNat ≤ s.toNat - 1 ∧ s.toNat - 1 < b.toNat) := fun h => h1 _ h.1 h.2 m
    have f2 : ¬ (b.toNat ≤ s.toNat - 1 ∧ s.toNat - 1 < a.toNat) := fun h => h2 _ h.1 h.2 m
    constructor <;> constructor <;> intros <;> omega
  · have hs0 : s.toNat = 0 := by omega
    constructor <;> constructor <;> intros <;> omega

theorem word_chain (bcs : ByteClassSet) (hw : ∀ c, c < 255 → RegexSyntax.isWordByte c.toUInt8 ≠
      RegexSyntax.isWordByte (c + 1).toUInt8 → BcMk bcs c) (a : Nat) :
    ∀ d, a + d ≤ 255 → (∀ c, a ≤ c → c < a + d → ¬ BcMk bcs c) →
      RegexSyntax.isWordByte a.toUInt8 = RegexSyntax.isWordByte (a + d).toUInt8 := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro h1 h2
    have e1 := ih (by omega) (fun c hc1 hc2 => h2 c hc1 (by omega))
    have e2 : RegexSyntax.isWordByte (a + d).toUInt8 = RegexSyntax.isWordByte (a + d + 1).toUInt8 := by
      by_cases hne : RegexSyntax.isWordByte (a + d).toUInt8 = RegexSyntax.isWordByte (a + d + 1).toUInt8
      · exact hne
      · exact (h2 (a + d) (by omega) (by omega) (hw (a + d) (by omega) hne)).elim
    rw [e1, e2]
    rfl

theorem beq_of_rng (bcs : ByteClassSet) (t a b : UInt8) (hr : BcRng bcs t t) (hu : BcUnm bcs a.toNat b.toNat) :
    (a == t) = (b == t) := by
  have := (rngMk_iff bcs t t a b hr hu).1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h; subst h; apply UInt8.toNat_inj.1; omega
  · intro h; subst h; apply UInt8.toNat_inj.1; omega

theorem NfaGood.byteEquiv {lm : LookMatcher} {nfa : NFA} (hg : NfaGood lm nfa) (a b : UInt8)
    (h : nfa.byteClassSet.byteClasses.get a = nfa.byteClassSet.byteClasses.get b) : nfa.ByteEquiv a b := by
  have hu := unm_of_eq _ a b h
  refine ⟨fun q hq => ?_, fun hlf => ?_, fun hcr => ?_, fun hw => ?_⟩
  · have hm := hg.marks q.asUsize hq
    have e : nfa.state q = nfa.states[q.asUsize] := by
      simp [NFA.state, getElem!_pos, hq]
    rw [e]
    revert hm
    generalize nfa.states[q.asUsize] = st
    cases st <;> simp only [StMarks]
    · intro hr
      obtain ⟨i1, i2⟩ := rngMk_iff _ _ _ a b hr hu
      rw [Bool.eq_iff_iff]
      simp only [Nfa.Thompson.Transition.matchesByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
      exact i1
    · intro hr
      rename_i s
      refine sparse_matchesByte_congr s a b (fun t ht => ⟨?_, ?_⟩)
      · obtain ⟨i1, i2⟩ := rngMk_iff _ _ _ a b (hr t ht) hu
        simp only [gt_iff_lt, UInt8.lt_iff_toNat_lt]
        exact i2
      · obtain ⟨i1, i2⟩ := rngMk_iff _ _ _ a b (hr t ht) hu
        rw [Bool.eq_iff_iff]
        simp only [Nfa.Thompson.Transition.matchesByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
        exact i1
    all_goals (intro _; trivial)
  · simp only [LookSet.containsAnchorLf, Bool.or_eq_true] at hlf
    rw [← hg.lm_eq] at *
    rcases hlf with hl | hl
    · exact beq_of_rng _ _ a b (hg.lsa .startLF hl) hu
    · exact beq_of_rng _ _ a b (hg.lsa .endLF hl) hu
  · simp only [LookSet.containsAnchorCrlf, Bool.or_eq_true] at hcr
    rcases hcr with hl | hl
    · exact ⟨beq_of_rng _ _ a b (hg.lsa .startCRLF hl).1 hu, beq_of_rng _ _ a b (hg.lsa .startCRLF hl).2 hu⟩
    · exact ⟨beq_of_rng _ _ a b (hg.lsa .endCRLF hl).1 hu, beq_of_rng _ _ a b (hg.lsa .endCRLF hl).2 hu⟩
  · have key : (∀ c, c < 255 → RegexSyntax.isWordByte c.toUInt8 ≠ RegexSyntax.isWordByte (c + 1).toUInt8 →
        BcMk nfa.byteClassSet c) → RegexSyntax.isWordByte a = RegexSyntax.isWordByte b := by
      intro hwm
      have ha := a.toNat_lt
      have hb := b.toNat_lt
      have e1 : ∀ x : UInt8, x.toNat.toUInt8 = x := fun x => by simp
      rw [← e1 a, ← e1 b]
      obtain ⟨u1, u2⟩ := hu
      by_cases hab : a.toNat ≤ b.toNat
      · have := word_chain nfa.byteClassSet hwm a.toNat (b.toNat - a.toNat) (by omega)
          (fun c h1 h2 => u1 c h1 (by omega))
        rw [show a.toNat + (b.toNat - a.toNat) = b.toNat by omega] at this
        exact this
      · have := word_chain nfa.byteClassSet hwm b.toNat (a.toNat - b.toNat) (by omega)
          (fun c h1 h2 => u2 c h1 (by omega))
        rw [show b.toNat + (a.toNat - b.toNat) = a.toNat by omega] at this
        exact this.symm
    simp only [LookSet.containsWord, LookSet.containsWordUnicode, LookSet.containsWordAscii, Bool.or_eq_true] at hw
    rcases hw with (((((hl|hl)|hl)|hl)|hl)|hl)|(((((hl|hl)|hl)|hl)|hl)|hl)
    · exact key (hg.lsa .wordUnicode hl)
    · exact key (hg.lsa .wordUnicodeNegate hl)
    · exact key (hg.lsa .wordStartUnicode hl)
    · exact key (hg.lsa .wordEndUnicode hl)
    · exact key (hg.lsa .wordStartHalfUnicode hl)
    · exact key (hg.lsa .wordEndHalfUnicode hl)
    · exact key (hg.lsa .wordAscii hl)
    · exact key (hg.lsa .wordAsciiNegate hl)
    · exact key (hg.lsa .wordStartAscii hl)
    · exact key (hg.lsa .wordEndAscii hl)
    · exact key (hg.lsa .wordStartHalfAscii hl)
    · exact key (hg.lsa .wordEndHalfAscii hl)

theorem compile_lookSummary (comp : Compiler) (hirs : Array RegexSyntax.Hir) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) : nfa.LookSummary := by
  obtain ⟨b, a, u, hb⟩ := compile_build comp hirs nfa hcomp
  obtain ⟨-, hg⟩ := build_good b a u nfa hb
  intro q l n hq
  by_cases h : q.asUsize < nfa.states.size
  · refine hg.looks q.asUsize l n ?_
    rw [Array.getElem?_eq_getElem h]
    rw [NFA.state, getElem!_pos nfa.states q.asUsize h] at hq
    rw [hq]
  · exfalso
    rw [NFA.state, getElem!_neg nfa.states q.asUsize h] at hq
    cases hq

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_lookSummary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_lookSummary

theorem compile_size (comp : Compiler) (hirs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) : nfa.states.size ≤ StateID.LIMIT := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hsz := Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  have := (build_good b a u nfa hbuild).1
  omega

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_size

theorem compile_byteSummary (comp : Compiler) (hirs : Array RegexSyntax.Hir) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) : nfa.ByteSummary := by
  obtain ⟨b, a, u, hb⟩ := compile_build comp hirs nfa hcomp
  obtain ⟨-, hg⟩ := build_good b a u nfa hb
  exact fun x y h => hg.byteEquiv x y h

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_byteSummary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_byteSummary

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17g1: `buildFromNfa_wf` and the helpers of the cache proofs that do not read `Cache.Ok` (session 385)

P20.17g's other eight theorems wait for the user's answers to Q-64 and Q-65 (DECISIONS.md PR-49, PR-50). What is
here does not depend on either: the tag bits of a `LazyStateID` as `Nat.testBit`, the `runOn` of the `LazyM` monad,
the explicit result of `pushState`, `setAllTransitions` and `initCache`, and what `DFA.Wf` says of the classes. -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexAutomata.Util.Alphabet (ByteClasses ByteSet ByteClassSet)
open LazyStateID

theorem and_pow_pos (v k : Nat) : (decide (v &&& 2^k > 0)) = v.testBit k := by
  by_cases h : v.testBit k = true
  · have : v &&& 2^k = 2^k := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; simp [h]
      · simp [hi]
    simp [this, h, Nat.two_pow_pos]
  · have : v &&& 2^k = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; simp at h; simp [h]
      · simp [hi]
    simp [this]; simpa using h

theorem LazyStateID.isUnknown_eq (s : LazyStateID) : s.isUnknown = s.val.toNat.testBit 31 := by
  unfold isUnknown asUsizeUnchecked MASK_UNKNOWN MAX_BIT
  exact and_pow_pos _ 31
theorem LazyStateID.isDead_eq (s : LazyStateID) : s.isDead = s.val.toNat.testBit 30 := by
  unfold isDead asUsizeUnchecked MASK_DEAD MAX_BIT
  exact and_pow_pos _ 30
theorem LazyStateID.isQuit_eq (s : LazyStateID) : s.isQuit = s.val.toNat.testBit 29 := by
  unfold isQuit asUsizeUnchecked MASK_QUIT MAX_BIT
  exact and_pow_pos _ 29
theorem LazyStateID.isStart_eq (s : LazyStateID) : s.isStart = s.val.toNat.testBit 28 := by
  unfold isStart asUsizeUnchecked MASK_START MAX_BIT
  exact and_pow_pos _ 28
theorem LazyStateID.isMatch_eq (s : LazyStateID) : s.isMatch = s.val.toNat.testBit 27 := by
  unfold isMatch asUsizeUnchecked MASK_MATCH MAX_BIT
  exact and_pow_pos _ 27
theorem LazyStateID.untagged_eq (s : LazyStateID) : s.asUsizeUntagged = s.val.toNat % 2^27 := by
  unfold asUsizeUntagged asUsizeUnchecked MAX MASK_MATCH MAX_BIT
  rw [show (1 <<< (31 - 4) : Nat) = 2^27 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem LazyStateID.newUnchecked_val (n : Nat) (h : n < 2^32) : (newUnchecked n).val.toNat = n := by
  simp [newUnchecked, Nat.toUInt32, Nat.mod_eq_of_lt h]
theorem LazyStateID.val_lt (s : LazyStateID) : s.val.toNat < 2^32 := s.val.toNat_lt

/-- The five tag operations set one bit. -/
theorem LazyStateID.toUnknown_val (s : LazyStateID) : s.toUnknown.val.toNat = s.val.toNat ||| 2^31 := by
  unfold toUnknown asUsizeUnchecked MASK_UNKNOWN MAX_BIT
  rw [newUnchecked_val _ (by have := s.val_lt; exact Nat.or_lt_two_pow this (by decide))]; rfl
theorem LazyStateID.toDead_val (s : LazyStateID) : s.toDead.val.toNat = s.val.toNat ||| 2^30 := by
  unfold toDead asUsizeUnchecked MASK_DEAD MAX_BIT
  rw [newUnchecked_val _ (by have := s.val_lt; exact Nat.or_lt_two_pow this (by decide))]; rfl
theorem LazyStateID.toQuit_val (s : LazyStateID) : s.toQuit.val.toNat = s.val.toNat ||| 2^29 := by
  unfold toQuit asUsizeUnchecked MASK_QUIT MAX_BIT
  rw [newUnchecked_val _ (by have := s.val_lt; exact Nat.or_lt_two_pow this (by decide))]; rfl
theorem LazyStateID.toStart_val (s : LazyStateID) : s.toStart.val.toNat = s.val.toNat ||| 2^28 := by
  unfold toStart asUsizeUnchecked MASK_START MAX_BIT
  rw [newUnchecked_val _ (by have := s.val_lt; exact Nat.or_lt_two_pow this (by decide))]; rfl
theorem LazyStateID.toMatch_val (s : LazyStateID) : s.toMatch.val.toNat = s.val.toNat ||| 2^27 := by
  unfold toMatch asUsizeUnchecked MASK_MATCH MAX_BIT
  rw [newUnchecked_val _ (by have := s.val_lt; exact Nat.or_lt_two_pow this (by decide))]; rfl

theorem or_pow_mod (x k : Nat) (hk : 27 ≤ k) : (x ||| 2^k) % 2^27 = x % 2^27 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < 27
  · have : k ≠ i := by omega
    simp [hi, this]
  · simp [hi]

theorem LazyStateID.untagged_toUnknown (s : LazyStateID) : s.toUnknown.asUsizeUntagged = s.asUsizeUntagged := by
  rw [untagged_eq, untagged_eq, toUnknown_val]; exact or_pow_mod _ 31 (by decide)
@[simp] theorem LazyStateID.isUnknown_toUnknown (s : LazyStateID) : s.toUnknown.isUnknown = true := by
  rw [isUnknown_eq, toUnknown_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isUnknown_eq]
@[simp] theorem LazyStateID.isDead_toUnknown (s : LazyStateID) : s.toUnknown.isDead = s.isDead := by
  rw [isDead_eq, toUnknown_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isDead_eq]
@[simp] theorem LazyStateID.isQuit_toUnknown (s : LazyStateID) : s.toUnknown.isQuit = s.isQuit := by
  rw [isQuit_eq, toUnknown_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isQuit_eq]
@[simp] theorem LazyStateID.isStart_toUnknown (s : LazyStateID) : s.toUnknown.isStart = s.isStart := by
  rw [isStart_eq, toUnknown_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isStart_eq]
@[simp] theorem LazyStateID.isMatch_toUnknown (s : LazyStateID) : s.toUnknown.isMatch = s.isMatch := by
  rw [isMatch_eq, toUnknown_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isMatch_eq]
theorem LazyStateID.untagged_toDead (s : LazyStateID) : s.toDead.asUsizeUntagged = s.asUsizeUntagged := by
  rw [untagged_eq, untagged_eq, toDead_val]; exact or_pow_mod _ 30 (by decide)
@[simp] theorem LazyStateID.isUnknown_toDead (s : LazyStateID) : s.toDead.isUnknown = s.isUnknown := by
  rw [isUnknown_eq, toDead_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isUnknown_eq]
@[simp] theorem LazyStateID.isDead_toDead (s : LazyStateID) : s.toDead.isDead = true := by
  rw [isDead_eq, toDead_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isDead_eq]
@[simp] theorem LazyStateID.isQuit_toDead (s : LazyStateID) : s.toDead.isQuit = s.isQuit := by
  rw [isQuit_eq, toDead_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isQuit_eq]
@[simp] theorem LazyStateID.isStart_toDead (s : LazyStateID) : s.toDead.isStart = s.isStart := by
  rw [isStart_eq, toDead_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isStart_eq]
@[simp] theorem LazyStateID.isMatch_toDead (s : LazyStateID) : s.toDead.isMatch = s.isMatch := by
  rw [isMatch_eq, toDead_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isMatch_eq]
theorem LazyStateID.untagged_toQuit (s : LazyStateID) : s.toQuit.asUsizeUntagged = s.asUsizeUntagged := by
  rw [untagged_eq, untagged_eq, toQuit_val]; exact or_pow_mod _ 29 (by decide)
@[simp] theorem LazyStateID.isUnknown_toQuit (s : LazyStateID) : s.toQuit.isUnknown = s.isUnknown := by
  rw [isUnknown_eq, toQuit_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isUnknown_eq]
@[simp] theorem LazyStateID.isDead_toQuit (s : LazyStateID) : s.toQuit.isDead = s.isDead := by
  rw [isDead_eq, toQuit_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isDead_eq]
@[simp] theorem LazyStateID.isQuit_toQuit (s : LazyStateID) : s.toQuit.isQuit = true := by
  rw [isQuit_eq, toQuit_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isQuit_eq]
@[simp] theorem LazyStateID.isStart_toQuit (s : LazyStateID) : s.toQuit.isStart = s.isStart := by
  rw [isStart_eq, toQuit_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isStart_eq]
@[simp] theorem LazyStateID.isMatch_toQuit (s : LazyStateID) : s.toQuit.isMatch = s.isMatch := by
  rw [isMatch_eq, toQuit_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isMatch_eq]
theorem LazyStateID.untagged_toStart (s : LazyStateID) : s.toStart.asUsizeUntagged = s.asUsizeUntagged := by
  rw [untagged_eq, untagged_eq, toStart_val]; exact or_pow_mod _ 28 (by decide)
@[simp] theorem LazyStateID.isUnknown_toStart (s : LazyStateID) : s.toStart.isUnknown = s.isUnknown := by
  rw [isUnknown_eq, toStart_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isUnknown_eq]
@[simp] theorem LazyStateID.isDead_toStart (s : LazyStateID) : s.toStart.isDead = s.isDead := by
  rw [isDead_eq, toStart_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isDead_eq]
@[simp] theorem LazyStateID.isQuit_toStart (s : LazyStateID) : s.toStart.isQuit = s.isQuit := by
  rw [isQuit_eq, toStart_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isQuit_eq]
@[simp] theorem LazyStateID.isStart_toStart (s : LazyStateID) : s.toStart.isStart = true := by
  rw [isStart_eq, toStart_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isStart_eq]
@[simp] theorem LazyStateID.isMatch_toStart (s : LazyStateID) : s.toStart.isMatch = s.isMatch := by
  rw [isMatch_eq, toStart_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isMatch_eq]
theorem LazyStateID.untagged_toMatch (s : LazyStateID) : s.toMatch.asUsizeUntagged = s.asUsizeUntagged := by
  rw [untagged_eq, untagged_eq, toMatch_val]; exact or_pow_mod _ 27 (by decide)
@[simp] theorem LazyStateID.isUnknown_toMatch (s : LazyStateID) : s.toMatch.isUnknown = s.isUnknown := by
  rw [isUnknown_eq, toMatch_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isUnknown_eq]
@[simp] theorem LazyStateID.isDead_toMatch (s : LazyStateID) : s.toMatch.isDead = s.isDead := by
  rw [isDead_eq, toMatch_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isDead_eq]
@[simp] theorem LazyStateID.isQuit_toMatch (s : LazyStateID) : s.toMatch.isQuit = s.isQuit := by
  rw [isQuit_eq, toMatch_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isQuit_eq]
@[simp] theorem LazyStateID.isStart_toMatch (s : LazyStateID) : s.toMatch.isStart = s.isStart := by
  rw [isStart_eq, toMatch_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isStart_eq]
@[simp] theorem LazyStateID.isMatch_toMatch (s : LazyStateID) : s.toMatch.isMatch = true := by
  rw [isMatch_eq, toMatch_val, Nat.testBit_or, Nat.testBit_two_pow]; first | rfl | simp [isMatch_eq]



theorem runOn_pure {ε α} (a : α) (c : Cache) : (pure a : LazyM ε α).runOn c = (.ok a, c) := rfl
theorem runOn_bind {ε α β} (x : LazyM ε α) (f : α → LazyM ε β) (c : Cache) :
    (x >>= f).runOn c = match x.runOn c with
      | (.ok a, c') => (f a).runOn c'
      | (.error e, c') => (.error e, c') := by
  unfold LazyM.runOn
  have : ((x >>= f).run.run c) = (x.run >>= ExceptT.bindCont f).run c := rfl
  rw [this, StateT.run_bind]
  generalize x.run.run c = r
  obtain ⟨r, c'⟩ := r
  cases r <;> rfl
theorem runOn_get {ε} (c : Cache) : (get : LazyM ε Cache).runOn c = (.ok c, c) := rfl
theorem runOn_modify {ε} (f : Cache → Cache) (c : Cache) : (modify f : LazyM ε Unit).runOn c = (.ok (), f c) := rfl
theorem runOn_throw {ε α} (e : ε) (c : Cache) : (throw e : LazyM ε α).runOn c = (.error e, c) := rfl
theorem runOn_lift {ε α} (x : StateM Cache α) (c : Cache) :
    (liftM x : LazyM ε α).runOn c = (.ok (x.run c).1, (x.run c).2) := rfl

theorem forIn_modify {ε β} (l : List β) (g : β → Cache → Cache) (c : Cache) :
    (forIn (m := LazyM ε) l () (fun b _ => do
        (liftM (modify (g b) : StateM Cache Unit) : LazyM ε Unit); pure (ForInStep.yield ()))).runOn c
      = (.ok (), l.foldl (fun c b => g b c) c) := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih =>
    simp only [List.forIn_cons, runOn_bind]
    have h1 : (liftM (modify (g b) : StateM Cache Unit) : LazyM ε Unit).runOn c = (.ok (), g b c) := rfl
    simp only [h1, runOn_pure]
    exact ih _


/-- The quit transitions `pushState` sets in the new row. -/
def qsetT (dfa : DFA) (id : LazyStateID) (t : Array LazyStateID) : Array LazyStateID :=
  dfa.quitset.iter.toList.foldl
    (fun t b => t.set! (id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b)) dfa.quitId) t

theorem foldl_trans (l : List UInt8) (dfa : DFA) (id : LazyStateID) (c : Cache) :
    l.foldl (fun c b => { c with trans := c.trans.set! (id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b)) dfa.quitId }) c
      = { c with trans := l.foldl (fun t b => t.set! (id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b)) dfa.quitId) c.trans } := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih => exact ih _

theorem quit_loop (dfa : DFA) (id : LazyStateID) (c : Cache) :
    (forIn (m := LazyM CacheError) dfa.quitset.iter PUnit.unit (fun b _ => do
        liftM (Lazy.setTransition dfa id (.u8 b) dfa.quitId); pure (ForInStep.yield PUnit.unit))).runOn c
      = (.ok (), { c with trans := qsetT dfa id c.trans }) := by
  rw [← Array.forIn_toList]
  have := forIn_modify (ε := CacheError) dfa.quitset.iter.toList
    (fun b c => { c with trans := c.trans.set! (id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b)) dfa.quitId }) c
  rw [foldl_trans] at this
  exact this

theorem pushState_run (dfa : DFA) (state : State) (id id' : LazyStateID) (c : Cache)
    (hid : id' = if state.isMatch then id.toMatch else id) :
    (Lazy.pushState dfa state id).runOn c =
      (.ok id',
        { c with
          trans := (if (!dfa.quitset.isEmpty && !dfa.isSentinel id') = true
            then qsetT dfa id' else fun t => t) (c.trans ++ Array.replicate dfa.stride dfa.unknownId)
          memoryUsageState := c.memoryUsageState + state.memoryUsage
          states := c.states.push state
          statesToId := c.statesToId.insert state id' }) := by
  unfold Lazy.pushState
  cases hm : state.isMatch
  · simp only [hm, Bool.false_eq_true, ite_false] at hid ⊢
    rw [hid]
    by_cases hq : (!dfa.quitset.isEmpty && !dfa.isSentinel id) = true
    · simp only [hq, ite_true, runOn_bind, runOn_modify, runOn_pure]
      rw [quit_loop]
    · simp only [hq, Bool.false_eq_true, ite_false, runOn_bind, runOn_modify, runOn_pure]
  · simp only [hm, ite_true] at hid ⊢
    rw [hid]
    by_cases hq : (!dfa.quitset.isEmpty && !dfa.isSentinel id.toMatch) = true
    · simp only [hq, ite_true, runOn_bind, runOn_modify, runOn_pure]
      rw [quit_loop]
    · simp only [hq, Bool.false_eq_true, ite_false, runOn_bind, runOn_modify, runOn_pure]



theorem reps_loop (cl : ByteClasses) (l : List Nat) :
    ∀ (out : Array Util.Alphabet.Unit) (lc : Option UInt8),
    (∀ c, lc = some c → ∃ u ∈ out, ∃ b', u = Util.Alphabet.Unit.u8 b' ∧ cl.get b' = c) →
    (∀ u ∈ out, ∃ b', u = Util.Alphabet.Unit.u8 b') →
    let r := forIn (m := Id) l (out, lc) (fun b __s =>
            if (__s.snd != some (cl.get b.toUInt8)) = true then
              pure (ForInStep.yield (__s.fst.push (Util.Alphabet.Unit.u8 b.toUInt8), some (cl.get b.toUInt8)))
            else pure (ForInStep.yield (__s.fst, __s.snd)))
    (∀ u ∈ out, u ∈ r.1) ∧ (∀ b ∈ l, ∃ u ∈ r.1, ∃ b', u = Util.Alphabet.Unit.u8 b' ∧ cl.get b' = cl.get b.toUInt8) ∧
      (∀ u ∈ r.1, ∃ b', u = Util.Alphabet.Unit.u8 b') := by
  induction l with
  | nil => intro out lc _ ho; exact ⟨fun u hu => hu, fun b hb => by simp at hb, ho⟩
  | cons b l ih =>
    intro out lc hlc ho
    simp only [List.forIn_cons]
    by_cases hne : (lc != some (cl.get b.toUInt8)) = true
    · simp only [hne, ite_true, pure_bind]
      obtain ⟨h1, h2, h3⟩ := ih (out.push (Util.Alphabet.Unit.u8 b.toUInt8)) (some (cl.get b.toUInt8))
        (fun c hc => by
          cases hc
          exact ⟨_, Array.mem_push_self, _, rfl, rfl⟩)
        (fun u hu => by
          rcases Array.mem_push.mp hu with hu | hu
          · exact ho u hu
          · exact ⟨_, hu⟩)
      refine ⟨fun u hu => h1 u (Array.mem_push_of_mem _ hu), fun b' hb' => ?_, h3⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact h1 _ Array.mem_push_self |> fun h => ⟨_, h, _, rfl, rfl⟩
      · exact h2 b' hb'
    · simp only [hne, Bool.false_eq_true, ite_false, pure_bind]
      obtain ⟨h1, h2, h3⟩ := ih out lc hlc ho
      refine ⟨h1, fun b' hb' => ?_, h3⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · have : lc = some (cl.get b'.toUInt8) := by simpa using hne
        obtain ⟨u, hu, b'', hb'', hc⟩ := hlc _ this
        exact ⟨u, h1 u hu, b'', hb'', hc⟩
      · exact h2 b' hb'

theorem reps_cover (cl : ByteClasses) :
    cl.eoi ∈ cl.representatives ∧
    (∀ b : UInt8, ∃ u ∈ cl.representatives, ∃ b', u = Util.Alphabet.Unit.u8 b' ∧ cl.get b' = cl.get b) ∧
    (∀ u ∈ cl.representatives, u = cl.eoi ∨ ∃ b', u = Util.Alphabet.Unit.u8 b') := by
  have key := reps_loop cl (List.range' 0 256) #[] none (by simp) (by simp)
  have hrep : cl.representatives = (forIn (m := Id) (List.range' 0 256) ((#[] : Array Util.Alphabet.Unit), (none : Option UInt8))
      (fun b __s =>
            if (__s.snd != some (cl.get b.toUInt8)) = true then
              pure (ForInStep.yield (__s.fst.push (Util.Alphabet.Unit.u8 b.toUInt8), some (cl.get b.toUInt8)))
            else pure (ForInStep.yield (__s.fst, __s.snd)))).1.push cl.eoi := by
    unfold ByteClasses.representatives
    simp only [Option.getD_none, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run]
    rfl
  rw [hrep]
  simp only at key
  generalize (forIn (m := Id) (List.range' 0 256) ((#[] : Array Util.Alphabet.Unit), (none : Option UInt8))
      (fun b __s =>
            if (__s.snd != some (cl.get b.toUInt8)) = true then
              pure (ForInStep.yield (__s.fst.push (Util.Alphabet.Unit.u8 b.toUInt8), some (cl.get b.toUInt8)))
            else pure (ForInStep.yield (__s.fst, __s.snd)))) = r at key ⊢
  refine ⟨Array.mem_push_self, fun b => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, b', h1, h2⟩ := key.2.1 b.toNat (by simp [List.mem_range', b.toNat_lt])
    exact ⟨u, Array.mem_push_of_mem _ hu, b', h1, by rw [h2]; simp⟩
  · rcases Array.mem_push.mp hu with hu | hu
    · exact Or.inr (key.2.2 u hu)
    · exact Or.inl hu

theorem cntM_cover (s : ByteSet) : ∀ i, ∀ cls, cls ≤ cntM s i → ∃ b, b ≤ i ∧ cntM s b = cls := by
  intro i
  induction i with
  | zero =>
    intro cls h
    have h0 : cntM s 0 = 0 := by simp [cntM]
    exact ⟨0, Nat.le_refl _, by omega⟩
  | succ i ih =>
    intro cls h
    by_cases h1 : cls ≤ cntM s i
    · obtain ⟨b, hb, e⟩ := ih cls h1; exact ⟨b, by omega, e⟩
    · refine ⟨i + 1, Nat.le_refl _, ?_⟩
      rw [cntM_succ] at h ⊢
      split at h <;> split <;> omega

theorem classes_facts (cfg : Config) (nfa : Leangrep.RegexAutomata.Nfa.Thompson.NFA) (quit : ByteSet)
    (cl : ByteClasses) (hcl : cl = cfg.byteClassesFromNfa nfa quit) :
    (∀ cls, cls + 1 < cl.alphabetLen → ∃ b : UInt8, (cl.get b).toNat = cls) ∧ cl.alphabetLen ≤ 257 ∧
      cl.alphabetLen ≤ 1 <<< cl.stride2 := by
  have h2 : cl.alphabetLen ≤ 257 := by
    unfold ByteClasses.alphabetLen
    have := (cl.get 255).toNat_lt
    omega
  refine ⟨?_, h2, ?_⟩
  · have : ∀ s : ByteClassSet, ∀ cls, cls + 1 < s.byteClasses.alphabetLen → ∃ b : UInt8, (s.byteClasses.get b).toNat = cls := by
      intro s cls h
      unfold ByteClasses.alphabetLen at h
      rw [byteClasses_get] at h
      have h255 : (cntM s.set (255 : UInt8).toNat).toUInt8.toNat = cntM s.set 255 := by
        have := cntM_le s.set 255
        simp [Nat.mod_eq_of_lt (show cntM s.set 255 < 256 by omega)]
      have hcls : cls ≤ cntM s.set 255 := by omega
      obtain ⟨b, hb, e⟩ := cntM_cover s.set 255 cls hcls
      refine ⟨b.toUInt8, ?_⟩
      rw [byteClasses_get]
      have hb' : b.toUInt8.toNat = b := by simp [Nat.mod_eq_of_lt (show b < 256 by omega)]
      rw [hb', e]
      simp [Nat.mod_eq_of_lt (show cls < 256 by have := cntM_le s.set 255; omega)]
    subst hcl
    unfold Config.byteClassesFromNfa
    by_cases hb : (!cfg.getByteClasses) = true
    · simp only [hb, ite_true]
      intro cls h
      have h255 : ByteClasses.singletons.alphabetLen = 257 := by
        unfold ByteClasses.alphabetLen; rw [singletons_get]; rfl
      rw [h255] at h
      refine ⟨cls.toUInt8, ?_⟩
      rw [singletons_get]; simp [Nat.mod_eq_of_lt (show cls < 256 by omega)]
    · simp only [hb, Bool.false_eq_true, ite_false]
      exact this _
  · unfold ByteClasses.stride2
    have := Nat.lt_log2_self (n := cl.alphabetLen - 1)
    rw [Nat.one_shiftLeft]
    unfold ByteClasses.alphabetLen at *
    omega


theorem dead_isMatch : State.dead.isMatch = false := by decide

theorem nextStateIdFresh_run (c : Cache) (h : c.trans.size ≤ LazyStateID.MAX) :
    Lazy.nextStateIdFresh.runOn c = (.ok (newUnchecked c.trans.size), c) := by
  unfold Lazy.nextStateIdFresh
  simp only [runOn_bind, runOn_get, LazyStateID.new, show ¬ (c.trans.size > LazyStateID.MAX) from by omega, ite_false,
    runOn_pure]

theorem forIn_modify_st (l : List β) (g : β → Cache → Cache) (c : Cache) :
    (forIn (m := StateM Cache) l () (fun b _ => do modify (g b); pure (ForInStep.yield ()))).run c
      = ((), l.foldl (fun c b => g b c) c) := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih =>
    simp only [List.forIn_cons]
    exact ih _

/-- What `setAllTransitions` writes. -/
def setAllT (dfa : DFA) (from_ to : LazyStateID) (t : Array LazyStateID) : Array LazyStateID :=
  dfa.classes.representatives.toList.foldl
    (fun t u => t.set! (from_.asUsizeUntagged + dfa.classes.getByUnit u) to) t

theorem foldl_trans2 (l : List Util.Alphabet.Unit) (dfa : DFA) (from_ to : LazyStateID) (c : Cache) :
    l.foldl (fun c u => { c with trans := c.trans.set! (from_.asUsizeUntagged + dfa.classes.getByUnit u) to }) c
      = { c with trans := l.foldl (fun t u => t.set! (from_.asUsizeUntagged + dfa.classes.getByUnit u) to) c.trans } := by
  induction l generalizing c with
  | nil => rfl
  | cons b l ih => exact ih _

theorem setAll_run (dfa : DFA) (from_ to : LazyStateID) (c : Cache) :
    (Lazy.setAllTransitions dfa from_ to).run c = ((), { c with trans := setAllT dfa from_ to c.trans }) := by
  unfold Lazy.setAllTransitions
  rw [← Array.forIn_toList]
  have := forIn_modify_st dfa.classes.representatives.toList
    (fun u c => { c with trans := c.trans.set! (from_.asUsizeUntagged + dfa.classes.getByUnit u) to }) c
  rw [foldl_trans2] at this
  exact this


theorem classes_bound (cfg : Config) (nfa : Leangrep.RegexAutomata.Nfa.Thompson.NFA) (quit : ByteSet)
    (cl : ByteClasses) (hcl : cl = cfg.byteClassesFromNfa nfa quit) (b : UInt8) :
    (cl.get b).toNat + 1 < cl.alphabetLen := by
  have key : ∀ s : ByteClassSet, (s.byteClasses.get b).toNat + 1 < s.byteClasses.alphabetLen := by
    intro s
    unfold ByteClasses.alphabetLen
    rw [byteClasses_get, byteClasses_get]
    have h1 := cntM_le s.set b.toNat
    have h2 := cntM_le s.set (255 : UInt8).toNat
    have e255 : (255 : UInt8).toNat = 255 := rfl
    have h3 := cntM_mono s.set (show b.toNat ≤ (255 : UInt8).toNat from by have := b.toNat_lt; rw [e255]; omega)
    simp only [e255] at h2 h3 ⊢
    have e1 : (cntM s.set b.toNat).toUInt8.toNat = cntM s.set b.toNat := by
      have := b.toNat_lt
      simp [Nat.mod_eq_of_lt (show cntM s.set b.toNat < 256 by omega)]
    have e2 : (cntM s.set 255).toUInt8.toNat = cntM s.set 255 := by
      simp [Nat.mod_eq_of_lt (show cntM s.set 255 < 256 by omega)]
    omega
  subst hcl
  unfold Config.byteClassesFromNfa
  by_cases hb : (!cfg.getByteClasses) = true
  · simp only [hb, ite_true]
    have h255 : ByteClasses.singletons.alphabetLen = 257 := by
      unfold ByteClasses.alphabetLen; rw [singletons_get]; rfl
    rw [h255, singletons_get]
    have := b.toNat_lt
    omega
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact key _


theorem getElem!_set!' {α} [Inhabited α] (t : Array α) (i j : Nat) (v : α) :
    (t.set! i v)[j]! = if i = j ∧ i < t.size then v else t[j]! := by
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < t.size <;> simp [h2]
  · simp [h]
theorem getElem!_append_l {α} [Inhabited α] (a b : Array α) (j : Nat) (h : j < a.size) : (a ++ b)[j]! = a[j]! := by
  simp only [getElem!_def, Array.getElem?_append_left h]
theorem getElem!_replicate' {α} [Inhabited α] (n : Nat) (v : α) (j : Nat) (h : j < n) :
    (Array.replicate n v)[j]! = v := by
  simp [getElem!_def, h]
theorem getElem!_push_l {α} [Inhabited α] (a : Array α) (x : α) (j : Nat) (h : j < a.size) :
    (a.push x)[j]! = a[j]! := by
  simp only [getElem!_def, Array.getElem?_push]; simp [Nat.ne_of_lt h]
theorem getElem!_push_eq {α} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  simp [getElem!_def]

/-- What the cache operations read of the classes, from `DFA.Wf`: every class below the end of input's holds a
byte, no byte's class reaches it, the classes fit the stride, and four rows fit the ID space. -/
theorem DFA.Wf.facts {dfa : DFA} (h : dfa.Wf) :
    (∀ cls, cls + 1 < dfa.classes.alphabetLen → ∃ b : UInt8, (dfa.classes.get b).toNat = cls) ∧
    (∀ b : UInt8, (dfa.classes.get b).toNat + 1 < dfa.classes.alphabetLen) ∧
    dfa.classes.alphabetLen ≤ dfa.stride ∧ 2 ≤ dfa.classes.alphabetLen ∧ dfa.classes.alphabetLen ≤ 257 ∧
    4 * dfa.stride ≤ LazyStateID.MAX := by
  obtain ⟨h1, h2, h3, h4, mid, hm⟩ := h
  have hf := classes_facts dfa.config dfa.nfa dfa.quitset dfa.classes h4
  refine ⟨hf.1, fun b => classes_bound _ _ _ _ h4 b, ?_, ?_, hf.2.1, ?_⟩
  · unfold DFA.stride; rw [h1]; exact hf.2.2
  · unfold ByteClasses.alphabetLen; omega
  · unfold minimumLazyStateId at hm
    simp only [LazyStateID.new] at hm
    split at hm
    · simp at hm
    · rename_i hle
      unfold DFA.stride; rw [h1]
      simpa [MIN_STATES, SENTINEL_STATES] using hle

theorem setAllT_size (dfa : DFA) (from_ to : LazyStateID) (t : Array LazyStateID) :
    (setAllT dfa from_ to t).size = t.size := by
  unfold setAllT
  suffices ∀ (l : List Util.Alphabet.Unit) (t : Array LazyStateID),
      (l.foldl (fun t u => t.set! (from_.asUsizeUntagged + dfa.classes.getByUnit u) to) t).size = t.size from this _ _
  intro l
  induction l with
  | nil => intro t; rfl
  | cons u l ih => intro t; simp only [List.foldl_cons]; rw [ih, Array.size_set!]

open Classical in
theorem foldl_set_get {α} [Inhabited α] (f : β → Nat) (to : α) (l : List β) (t : Array α) (j : Nat) :
    (l.foldl (fun t u => t.set! (f u) to) t)[j]! = if (∃ u ∈ l, f u = j) ∧ j < t.size then to else t[j]! := by
  induction l generalizing t with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons]
    rw [ih, Array.size_set!, getElem!_set!']
    by_cases h1 : (∃ u' ∈ l, f u' = j) ∧ j < t.size
    · have : (∃ u' ∈ u :: l, f u' = j) ∧ j < t.size :=
        ⟨by obtain ⟨u', hu', e⟩ := h1.1; exact ⟨u', List.mem_cons_of_mem _ hu', e⟩, h1.2⟩
      rw [if_pos h1, if_pos this]
    · by_cases h2 : f u = j ∧ f u < t.size
      · have : (∃ u' ∈ u :: l, f u' = j) ∧ j < t.size := ⟨⟨u, List.mem_cons_self, h2.1⟩, h2.1 ▸ h2.2⟩
        rw [if_neg h1, if_pos h2, if_pos this]
      · have : ¬ ((∃ u' ∈ u :: l, f u' = j) ∧ j < t.size) := by
          rintro ⟨⟨u', hu', e⟩, hj⟩
          rcases List.mem_cons.mp hu' with rfl | hu'
          · exact h2 ⟨e, e ▸ hj⟩
          · exact h1 ⟨⟨u', hu', e⟩, hj⟩
        rw [if_neg h1, if_neg h2, if_neg this]

theorem eoi_get (cl : ByteClasses) (h : cl.alphabetLen ≤ 257) : cl.getByUnit cl.eoi = cl.alphabetLen - 1 := by
  unfold ByteClasses.getByUnit ByteClasses.eoi
  simp only [Nat.toUInt16, UInt16.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The row `from_` of a table after `setAllTransitions`: every class holds `to`, nothing else changes. -/
theorem setAllT_get (dfa : DFA) (hdfa : dfa.Wf) (from_ to : LazyStateID) (t : Array LazyStateID) (j : Nat) :
    (setAllT dfa from_ to t)[j]! =
      if from_.asUsizeUntagged ≤ j ∧ j < from_.asUsizeUntagged + dfa.classes.alphabetLen ∧ j < t.size then to else t[j]! := by
  obtain ⟨hcov, hbd, -, h2, h257, -⟩ := hdfa.facts
  obtain ⟨hr1, hr2, hr3⟩ := reps_cover dfa.classes
  have hbu : ∀ u ∈ dfa.classes.representatives, dfa.classes.getByUnit u < dfa.classes.alphabetLen := by
    intro u hu
    rcases hr3 u hu with rfl | ⟨b', rfl⟩
    · rw [eoi_get _ h257]; omega
    · exact Nat.lt_of_succ_lt (hbd b')
  unfold setAllT
  rw [foldl_set_get (fun u => from_.asUsizeUntagged + dfa.classes.getByUnit u)]
  have hmem : ∀ u, u ∈ dfa.classes.representatives.toList ↔ u ∈ dfa.classes.representatives := fun u => Array.mem_toList_iff
  by_cases hrow : from_.asUsizeUntagged ≤ j ∧ j < from_.asUsizeUntagged + dfa.classes.alphabetLen
  · have hex : ∃ u ∈ dfa.classes.representatives.toList, from_.asUsizeUntagged + dfa.classes.getByUnit u = j := by
      by_cases hl : j - from_.asUsizeUntagged + 1 < dfa.classes.alphabetLen
      · obtain ⟨b, hb⟩ := hcov _ hl
        obtain ⟨u, hu, b', rfl, hb'⟩ := hr2 b
        refine ⟨.u8 b', (hmem _).2 hu, ?_⟩
        show from_.asUsizeUntagged + (dfa.classes.get b').toNat = j
        rw [hb', hb]; omega
      · refine ⟨dfa.classes.eoi, (hmem _).2 hr1, ?_⟩
        rw [eoi_get _ h257]; omega
    by_cases ht : j < t.size
    · rw [if_pos ⟨hex, ht⟩, if_pos ⟨hrow.1, hrow.2, ht⟩]
    · rw [if_neg (fun h => ht h.2), if_neg (fun h => ht h.2.2)]
  · have : ¬ ∃ u ∈ dfa.classes.representatives.toList, from_.asUsizeUntagged + dfa.classes.getByUnit u = j := by
      rintro ⟨u, hu, e⟩
      have := hbu u ((hmem _).1 hu)
      exact hrow ⟨by omega, by omega⟩
    rw [if_neg (fun h => this h.1), if_neg (fun h => hrow ⟨h.1, h.2.1⟩)]


instance : LawfulBEq LazyStateID where
  eq_of_beq {a b} h := by
    cases a with | mk x => cases b with | mk y => 
    have : x == y := h
    rw [eq_of_beq this]
  rfl {a} := by
    cases a with | mk x => exact (beq_self_eq_true x)

theorem isSentinel_unk (dfa : DFA) : dfa.isSentinel dfa.unknownId = true := by simp [DFA.isSentinel]
theorem isSentinel_dead (dfa : DFA) : dfa.isSentinel dfa.deadId = true := by simp [DFA.isSentinel]
theorem isSentinel_quit (dfa : DFA) : dfa.isSentinel dfa.quitId = true := by simp [DFA.isSentinel]

/-- `initCache` after the start table is extended (copied). -/
def initTail (dfa : DFA) : LazyM CacheError Unit := do
  let dead := State.dead
  let unkId ← Lazy.pushState dfa dead (← Lazy.nextStateIdFresh).toUnknown
  let deadId ← Lazy.pushState dfa dead (← Lazy.nextStateIdFresh).toDead
  let quitId ← Lazy.pushState dfa dead (← Lazy.nextStateIdFresh).toQuit
  if unkId != dfa.unknownId || deadId != dfa.deadId || quitId != dfa.quitId then
    panic! "the sentinel states have the wrong IDs" -- unreachable: they are the first three states added
  Lazy.setAllTransitions dfa unkId unkId
  Lazy.setAllTransitions dfa deadId deadId
  Lazy.setAllTransitions dfa quitId quitId
  modify fun c => { c with statesToId := c.statesToId.insert dead deadId }

def startsLen (dfa : DFA) : Nat :=
  Start.len * 2 + (if dfa.config.getStartsForEachPattern then Start.len * dfa.patternLen else 0)

theorem initCache_eq (dfa : DFA) : Lazy.initCache dfa =
    (do modify (fun c => { c with starts := c.starts ++ Array.replicate (startsLen dfa) dfa.unknownId })
        initTail dfa) := by
  unfold Lazy.initCache initTail startsLen
  by_cases hs : dfa.config.getStartsForEachPattern = true
  · simp only [hs, ite_true]; rfl
  · simp only [hs, Bool.false_eq_true, ite_false, Nat.add_zero]; rfl


theorem stride_eq (dfa : DFA) : dfa.stride = 1 <<< dfa.stride2 := rfl

theorem push_sentinel (dfa : DFA) (c : Cache) (id : LazyStateID) (hs : dfa.isSentinel id = true) :
    (Lazy.pushState dfa State.dead id).runOn c =
      (.ok id, { c with
        trans := c.trans ++ Array.replicate dfa.stride dfa.unknownId
        memoryUsageState := c.memoryUsageState + State.dead.memoryUsage
        states := c.states.push State.dead
        statesToId := c.statesToId.insert State.dead id }) := by
  rw [pushState_run dfa State.dead id id c (by rw [dead_isMatch]; rfl)]
  simp [hs]

theorem initTail_run (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (h0 : c.trans = #[]) :
    (initTail dfa).runOn c = (.ok (), { c with
      trans := setAllT dfa dfa.quitId dfa.quitId (setAllT dfa dfa.deadId dfa.deadId
        (setAllT dfa dfa.unknownId dfa.unknownId (((c.trans ++ Array.replicate dfa.stride dfa.unknownId) ++
          Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId)))
      states := ((c.states.push State.dead).push State.dead).push State.dead
      statesToId := (((c.statesToId.insert State.dead dfa.unknownId).insert State.dead dfa.deadId).insert
        State.dead dfa.quitId).insert State.dead dfa.deadId
      memoryUsageState := c.memoryUsageState + State.dead.memoryUsage + State.dead.memoryUsage +
        State.dead.memoryUsage }) := by
  have hf := hdfa.facts
  have hs4 := hf.2.2.2.2.2
  have hst : dfa.stride = 1 <<< dfa.stride2 := rfl
  have hsz : c.trans.size = 0 := by rw [h0]; rfl
  unfold initTail
  have e1 : c.trans.size ≤ LazyStateID.MAX := by omega
  simp only [runOn_bind]
  rw [nextStateIdFresh_run c e1]
  have hu : (newUnchecked c.trans.size).toUnknown = dfa.unknownId := by rw [hsz]; rfl
  simp only [hu]
  rw [push_sentinel dfa c _ (isSentinel_unk dfa)]
  simp only [runOn_bind]
  have e2 : (c.trans ++ Array.replicate dfa.stride dfa.unknownId).size ≤ LazyStateID.MAX := by
    simp only [Array.size_append, Array.size_replicate]; omega
  rw [nextStateIdFresh_run _ e2]
  dsimp only
  have hsz1 : (c.trans ++ Array.replicate dfa.stride dfa.unknownId).size = dfa.stride := by
    simp only [Array.size_append, Array.size_replicate, hsz]; omega
  have hd : (newUnchecked (c.trans ++ Array.replicate dfa.stride dfa.unknownId).size).toDead = dfa.deadId := by
    rw [hsz1]; rfl
  simp only [hd]
  rw [push_sentinel dfa _ _ (isSentinel_dead dfa)]
  simp only [runOn_bind]
  have hsz2 : ((c.trans ++ Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId).size
      = 2 * dfa.stride := by
    simp only [Array.size_append, Array.size_replicate, hsz]; omega
  have e3 : (((c.trans ++ Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId)).size
      ≤ LazyStateID.MAX := by rw [hsz2]; omega
  rw [nextStateIdFresh_run _ e3]
  dsimp only
  have hq : (newUnchecked (((c.trans ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId)).size).toQuit = dfa.quitId := by
    rw [hsz2]
    show (newUnchecked (2 * dfa.stride)).toQuit = (newUnchecked (2 <<< dfa.stride2)).toQuit
    rw [Nat.shiftLeft_eq, ← Nat.one_shiftLeft, ← stride_eq]
  simp only [hq]
  rw [push_sentinel dfa _ _ (isSentinel_quit dfa)]
  simp only [runOn_bind, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false]
  simp only [runOn_lift, setAll_run, runOn_modify]


theorem new_configure_config (cfg : Config) : (Builder.new.configure cfg).config = cfg := by
  cases cfg
  simp [Builder.configure, Builder.new, Config.overwrite, Option.or_none]
  
theorem buildFromNfa_wf (cfg : Config) (nfa : NFA) (dfa : DFA)
    (hok : (Builder.new.configure cfg).buildFromNfa nfa = .ok dfa) :
    dfa.nfa = nfa ∧ dfa.config = cfg ∧ dfa.Wf := by
  unfold Builder.buildFromNfa at hok
  rw [new_configure_config] at hok
  generalize hq : cfg.quitSetFromNfa nfa = q at hok
  cases q with
  | error e => simp [hq, bind, Except.bind] at hok
  | ok quitset =>
    simp only [hq, bind, Except.bind, pure, Except.pure] at hok
    generalize hm : minimumLazyStateId (cfg.byteClassesFromNfa nfa quitset) = m at hok
    cases m with
    | error err =>
      split at hok <;> (try split at hok) <;> simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hok
    | ok mid =>
      have key : ∃ cc, dfa = { config := cfg, nfa := nfa, stride2 := (cfg.byteClassesFromNfa nfa quitset).stride2, startMap := StartByteMap.new nfa.lookMatcher, classes := cfg.byteClassesFromNfa nfa quitset, quitset := quitset, cacheCapacity := cc } := by
        split at hok <;> (try split at hok) <;>
          (simp only [throw, throwThe, MonadExceptOf.throw, Except.ok.injEq, reduceCtorEq] at hok) <;>
          exact ⟨_, hok.symm⟩
      obtain ⟨cc, rfl⟩ := key
      exact ⟨rfl, rfl, rfl, rfl, hq, rfl, mid, hm⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.buildFromNfa_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms buildFromNfa_wf

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17k: the start-tagged state and the prefilter's jump (PLAN.md P20.17k, session 386)

`prefilter_find_le`: whatever prefilter, a candidate does not start after the span's end. The kinds, one lemma each:
`Memchr.memchr*` and `byteSetFind` return an index below the span's end (`memchr_eq_some_iff`), the memmem finder an
index `r` with `r + needle.size ≤ stop` (`findSmall_le`, `findLarge_le`: induction on the loops of `TwoWay.find`, whose
helpers are private: `memTW` is an alias for them), Rabin-Karp a match that starts at a scan position at most `stop`
(`findFrom_le`, `findSkipFrom_le`), Aho-Corasick a match that ends where the scan is (`findFwdGo_le`). -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/- FRAGILE: this `run_cmd` reaches into the port's PRIVATE constants `findSmall`, `findLarge`, `smallStep`, `largeStep`,
`smallStep_ge`, `largeStep_ge` and `matchRight_ge` of `Leangrep.Memchr.memmem.TwoWay` (`Leangrep/Memchr.lean`) by their mangled
names (`_private.CODE.Leangrep.Memchr.0.…`) and gives them the aliases `memTW.*`. Why: `twoWay_find_le` needs an induction on the
loops of `TwoWay.find`, and no public lemma about them exists (`Choice.find_memmem_exact` assumes `hTW` instead). Failure mode: a
rename or a change of privacy in `Leangrep/Memchr.lean` turns the `memTW.*` names into a build error here, not a wrong proof. -/
open Lean Elab Command in
run_cmd do
  let pfx := Name.mkNum (`_private.CODE.Leangrep.Memchr) 0
  for n in [`findSmall, `findLarge, `smallStep, `largeStep, `smallStep_ge, `largeStep_ge, `matchRight_ge] do
    modifyEnv fun env => addAlias env (`memTW ++ n) (pfx ++ `Leangrep.Memchr.memmem.TwoWay ++ n)

open Leangrep.Memchr.memmem in
theorem findSmall_le (self : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray) (stop period : Nat) (r : Nat)
    (hn : 0 < needle.size) (hp : 0 < period) :
    ∀ (m pos shift : Nat) (ps : PrefilterState), stop + 1 - pos ≤ m →
      memTW.findSmall self pre hay needle stop period pos shift ps hn hp = some r → r + needle.size ≤ stop := by
  intro m
  induction m with
  | zero =>
    intro pos shift ps hm h
    rw [memTW.findSmall] at h
    split at h
    · omega
    · cases h
  | succ m ih =>
    intro pos shift ps hm h
    rw [memTW.findSmall] at h
    by_cases hc : pos + needle.size ≤ stop
    · rw [if_pos hc] at h
      split at h
      · cases h
      · rename_i pos1 shift1 i ps1 hstep
        obtain ⟨hp1, hci⟩ := memTW.smallStep_ge hstep
        split at h
        · cases h
        · rename_i hgt
          split at h
          · exact ih _ _ _ (by omega) h
          · have hi := memTW.matchRight_ge (hay := hay) (needle := needle) (pos := pos1) (i := i)
            dsimp only at h
            split at h
            · exact ih _ _ _ (by omega) h
            · split at h
              · cases h; omega
              · exact ih _ _ _ (by omega) h
    · rw [if_neg hc] at h; cases h

open Leangrep.Memchr.memmem in
theorem findLarge_le (self : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray) (stop shift : Nat) (r : Nat)
    (hn : 0 < needle.size) (hs : 0 < shift) :
    ∀ (m pos : Nat) (ps : PrefilterState), stop + 1 - pos ≤ m →
      memTW.findLarge self pre hay needle stop shift pos ps hn hs = some r → r + needle.size ≤ stop := by
  intro m
  induction m with
  | zero =>
    intro pos ps hm h
    rw [memTW.findLarge] at h
    split at h
    · omega
    · cases h
  | succ m ih =>
    intro pos ps hm h
    rw [memTW.findLarge] at h
    by_cases hc : pos + needle.size ≤ stop
    · rw [if_pos hc] at h
      split at h
      · cases h
      · rename_i pos1 ps1 hstep
        have hp1 := memTW.largeStep_ge hstep
        split at h
        · cases h
        · rename_i hgt
          split at h
          · exact ih _ _ (by omega) h
          · have hi := memTW.matchRight_ge (hay := hay) (needle := needle) (pos := pos1) (i := self.criticalPos)
            dsimp only at h
            split at h
            · exact ih _ _ (by omega) h
            · split at h
              · cases h; omega
              · exact ih _ _ (by omega) h
    · rw [if_neg hc] at h; cases h

open Leangrep.Memchr.memmem in
theorem twoWay_find_le (tw : TwoWay) (pre : Option Prefilter) (hay needle : ByteArray) (start stop r : Nat)
    (hss : start ≤ stop) (h : tw.find pre hay needle start stop = some r) : r ≤ stop := by
  rw [TwoWay.find.eq_def] at h
  split at h
  · cases h; exact hss
  · rename_i hn
    have hn' : 0 < needle.size := Nat.pos_of_ne_zero hn
    split at h
    · split at h
      · have := findSmall_le tw pre hay needle stop _ r hn' ‹_› _ _ _ _ (Nat.le_refl _) h
        omega
      · cases h
    · split at h
      · have := findLarge_le tw pre hay needle stop _ r hn' ‹_› _ _ _ (Nat.le_refl _) h
        omega
      · cases h

theorem finder_find_le (f : Leangrep.Memchr.memmem.Finder) (hay : ByteArray) (start stop r : Nat)
    (hsz : hay.size < USize.size) (h : f.find hay start stop = some r) : r ≤ min stop hay.size := by
  unfold Leangrep.Memchr.memmem.Finder.find at h
  dsimp only at h
  have hcl : (Leangrep.Memchr.clamp hay start stop).1 ≤ (Leangrep.Memchr.clamp hay start stop).2 ∧
      (Leangrep.Memchr.clamp hay start stop).2 = min stop hay.size := by
    refine ⟨?_, ?_⟩ <;> simp only [Leangrep.Memchr.clamp] <;> omega
  generalize Leangrep.Memchr.clamp hay start stop = cl at h hcl
  obtain ⟨hcl1, hcl2⟩ := hcl
  split at h
  · cases h
  · split at h
    · cases h; omega
    · rename_i _ b _
      have := (Leangrep.Memchr.memchr_eq_some_iff b hay _ _ r hsz).mp h
      have h2 : min cl.2 hay.size = cl.2 := by omega
      rw [h2] at this
      have := this.2.1
      omega
    · have := twoWay_find_le _ _ _ _ _ _ _ hcl1 h
      omega

theorem byteSetFind_le (set hay : ByteArray) (stop : Nat) :
    ∀ (m start i : Nat), stop - start ≤ m → Leangrep.RegexAutomata.Util.Prefilter.Choice.byteSetFind set hay start stop = some i →
      i < stop := by
  intro m
  induction m with
  | zero =>
    intro start i hm h
    unfold Leangrep.RegexAutomata.Util.Prefilter.Choice.byteSetFind at h
    rw [if_neg (by omega)] at h; cases h
  | succ m ih =>
    intro start i hm h
    unfold Leangrep.RegexAutomata.Util.Prefilter.Choice.byteSetFind at h
    by_cases hc : start < stop
    · rw [if_pos hc] at h
      split at h
      · cases h; exact hc
      · exact ih _ _ (by omega) h
    · rw [if_neg hc] at h; cases h

open Leangrep.AhoCorasick.Packed in
theorem checkBucket_go_start (self : RabinKarp) (hash : UInt64) (hay : ByteArray) (pos stop : Nat)
    (bucket : Array (UInt64 × Nat)) :
    ∀ (n i : Nat) (m : Leangrep.AhoCorasick.Packed.Match), bucket.size - i ≤ n →
      RabinKarp.checkBucket.go self hash hay pos stop bucket i = some m → m.start = pos := by
  intro n
  induction n with
  | zero =>
    intro i m hn h
    rw [RabinKarp.checkBucket.go] at h
    rw [dif_neg (by omega)] at h; cases h
  | succ n ih =>
    intro i m hn h
    rw [RabinKarp.checkBucket.go] at h
    by_cases hi : i < bucket.size
    · rw [dif_pos hi] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · exact ih _ _ (by omega) h
    · rw [dif_neg hi] at h; cases h

open Leangrep.AhoCorasick.Packed in
theorem checkGroup_start (self : RabinKarp) (group : Array Nat) (hay : ByteArray) (pos stop : Nat) :
    ∀ (n i : Nat) (m : Leangrep.AhoCorasick.Packed.Match), group.size - i ≤ n →
      self.checkGroup group hay pos stop i = some m → m.start = pos := by
  intro n
  induction n with
  | zero =>
    intro i m hn h
    rw [RabinKarp.checkGroup] at h
    rw [dif_neg (by omega)] at h; cases h
  | succ n ih =>
    intro i m hn h
    rw [RabinKarp.checkGroup] at h
    by_cases hi : i < group.size
    · rw [dif_pos hi] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · exact ih _ _ (by omega) h
    · rw [dif_neg hi] at h; cases h

open Leangrep.AhoCorasick.Packed in
theorem checkBucket_start (self : RabinKarp) (hash : UInt64) (hay : ByteArray) (pos stop : Nat)
    (m : Leangrep.AhoCorasick.Packed.Match) (h : self.checkBucket hash hay pos stop = some m) : m.start = pos := by
  unfold RabinKarp.checkBucket at h
  exact checkBucket_go_start self _ hay pos stop _ _ 0 m (Nat.le_refl _) h

open Leangrep.AhoCorasick.Packed in
theorem candidate_start (self : RabinKarp) (s : RabinKarp.Skip) (hay : ByteArray) (pos stop : Nat) (b : UInt8)
    (m : Leangrep.AhoCorasick.Packed.Match) (h : self.candidate s hay pos stop b = some m) : m.start = pos := by
  unfold RabinKarp.candidate at h
  split at h
  · exact checkBucket_start self _ hay pos stop m h
  · exact checkGroup_start self _ hay pos stop _ 0 m (Nat.le_refl _) h

open Leangrep.AhoCorasick.Packed in
theorem findFrom_le (self : RabinKarp) (hay : ByteArray) (stop : Nat) :
    ∀ (n pos : Nat) (hash : UInt64) (m : Leangrep.AhoCorasick.Packed.Match), stop - pos ≤ n → pos ≤ stop →
      self.findFrom hay stop pos hash = some m → m.start ≤ stop := by
  intro n
  induction n with
  | zero =>
    intro pos hash m hn hp h
    rw [RabinKarp.findFrom] at h
    rcases hcb : self.checkBucket hash hay pos stop with _ | m'
    · rw [hcb] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hc; omega
    · rw [hcb] at h
      cases h
      have := checkBucket_start self _ hay pos stop _ hcb
      omega
  | succ n ih =>
    intro pos hash m hn hp h
    rw [RabinKarp.findFrom] at h
    rcases hcb : self.checkBucket hash hay pos stop with _ | m'
    · rw [hcb] at h
      dsimp only at h
      split at h
      · cases h
      · exact ih _ _ _ (by omega) (by omega) h
    · rw [hcb] at h
      cases h
      have := checkBucket_start self _ hay pos stop _ hcb
      omega

open Leangrep.AhoCorasick.Packed in
theorem findSkipFrom_le (self : RabinKarp) (s : RabinKarp.Skip) (hay : ByteArray) (stop : Nat) (lim : USize)
    (hl : lim.toNat ≤ hay.size) :
    ∀ (n : Nat) (i : USize) (m : Leangrep.AhoCorasick.Packed.Match), lim.toNat - i.toNat ≤ n →
      self.findSkipFrom s hay stop lim hl i = some m → ∃ j, j < lim.toNat ∧ m.start = j - s.k := by
  intro n
  induction n with
  | zero =>
    intro i m hn h
    rw [RabinKarp.findSkipFrom] at h
    split at h
    · rename_i hj
      have := USize.lt_iff_toNat_lt.mp hj.2
      have := USize.le_iff_toNat_le.mp hj.1
      omega
    · cases h
  | succ n ih =>
    intro i m hn h
    rw [RabinKarp.findSkipFrom] at h
    split at h
    · rename_i hj
      have hjl := USize.lt_iff_toNat_lt.mp hj.2
      have hij := USize.le_iff_toNat_le.mp hj.1
      split at h
      · rename_i m' hcd
        cases h
        exact ⟨_, hjl, candidate_start self s hay _ stop _ _ hcd⟩
      · have := Leangrep.Proofs.toNat_succ_of_lt _ lim hj.2
        exact ih _ _ (by omega) h
    · cases h

open Leangrep.AhoCorasick in
theorem findFwdGo_le {A : Type} [Automaton A] (aut : A) (hay : ByteArray) (anchored : Bool) (start stop : Nat) :
    ∀ (n pos sid : Nat) (mat : Option Leangrep.AhoCorasick.Packed.Match), stop - pos ≤ n →
      (∀ m0, mat = some m0 → m0.start ≤ stop) →
      ∀ m, findFwdGo aut hay anchored start stop pos sid mat = some m → m.start ≤ stop := by
  intro n
  induction n with
  | zero =>
    intro pos sid mat hn hmat m h
    rw [findFwdGo] at h
    rw [if_neg (by omega)] at h
    exact hmat m h
  | succ n ih =>
    intro pos sid mat hn hmat m h
    rw [findFwdGo] at h
    by_cases hp : pos < stop
    · rw [if_pos hp] at h
      dsimp only at h
      have hg : ∀ sid' : Nat, (getMatch aut sid' 0 (pos + 1)).start ≤ stop := by
        intro sid'
        simp only [getMatch]; omega
      split at h
      · split at h
        · exact hmat m h
        · split at h
          · refine ih _ _ _ (by omega) ?_ m h
            intro m0 hm0
            split at hm0
            · exact hmat m0 hm0
            · cases hm0; exact hg _
          · exact ih _ _ _ (by omega) hmat m h
      · exact ih _ _ _ (by omega) hmat m h
    · rw [if_neg hp] at h
      exact hmat m h

open Leangrep.AhoCorasick.Packed in
theorem findAt_le (self : RabinKarp) (hay : ByteArray) (pos stop : Nat)
    (m : Leangrep.AhoCorasick.Packed.Match) (h : self.findAt hay pos stop = some m) : m.start ≤ min stop hay.size := by
  unfold RabinKarp.findAt at h
  dsimp only at h
  by_cases hc : pos + self.hashLen > min stop hay.size
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    exact findFrom_le self hay _ _ pos _ m (Nat.le_refl _) (by omega) h

open Leangrep.AhoCorasick.Packed in
theorem findAtSkip_le (self : RabinKarp) (s : RabinKarp.Skip) (hay : ByteArray) (pos stop : Nat)
    (m : Leangrep.AhoCorasick.Packed.Match) (h : self.findAtSkip s hay pos stop = some m) :
    m.start ≤ min stop hay.size := by
  unfold RabinKarp.findAtSkip at h
  by_cases hs : hay.size < USize.size
  · rw [if_pos hs] at h
    dsimp only at h
    by_cases hc : pos + self.hashLen > min stop hay.size
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      by_cases hl : (min stop hay.size - self.hashLen + s.k + 1).toUSize.toNat ≤ hay.size
      · rw [dif_pos hl] at h
        obtain ⟨j, hj, hm⟩ := findSkipFrom_le self s hay _ _ hl _ _ m (Nat.le_refl _) h
        have h1 : (min stop hay.size - self.hashLen + s.k + 1).toUSize.toNat ≤
            min stop hay.size - self.hashLen + s.k + 1 := by
          simp only [Nat.toUSize]; exact Nat.mod_le _ _
        omega
      · rw [dif_neg hl] at h
        have := findAt_le self hay pos _ m h
        omega
  · rw [if_neg hs] at h
    exact findAt_le self hay pos _ m h

open Leangrep.AhoCorasick in
theorem tryFindFwd_le {A : Type} [Automaton A] (aut : A) (hay : ByteArray) (anchored : Bool) (start stop : Nat)
    (m : Leangrep.AhoCorasick.Packed.Match) (h : tryFindFwd aut hay anchored start stop = some m) :
    m.start ≤ min stop hay.size := by
  unfold tryFindFwd at h
  dsimp only at h
  by_cases hc : start > min stop hay.size
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    refine findFwdGo_le aut hay anchored start _ _ _ _ _ (Nat.le_refl _) ?_ m h
    intro m0 hm0
    split at hm0
    · cases hm0; simp only [getMatch]; omega
    · cases hm0

theorem prefilter_find_le (p : Util.Prefilter) (hay : ByteArray) (span sp : Span) (hspan : span.end ≤ hay.size)
    (hsz : hay.size < USize.size) (h : p.find hay span = some sp) : sp.start ≤ span.end := by
    have hm : min span.end hay.size ≤ span.end := Nat.min_le_left _ _
    unfold Util.Prefilter.find at h
    unfold Util.Prefilter.Choice.find at h
    split at h
    · rename_i b1 hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := ((Leangrep.Memchr.memchr_eq_some_iff _ hay _ _ i hsz).mp hi).2.1
      show i ≤ span.end
      omega
    · rename_i b1 b2 hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := ((Leangrep.Memchr.memchr2_eq_some_iff _ _ hay _ _ i hsz).mp hi).2.1
      show i ≤ span.end
      omega
    · rename_i b1 b2 b3 hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := ((Leangrep.Memchr.memchr3_eq_some_iff _ _ _ hay _ _ i hsz).mp hi).2.1
      show i ≤ span.end
      omega
    · rename_i finder hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := finder_find_le finder hay _ _ i hsz hi
      show i ≤ span.end
      omega
    · rename_i set hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      have := byteSetFind_le set hay _ _ _ _ (Nat.le_refl _) hi
      show i ≤ span.end
      omega
    · rename_i rk skip hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨mm, hmm, rfl⟩ := h
      show mm.start ≤ span.end
      cases skip with
      | none => 
        dsimp only at hmm
        have := findAt_le rk hay _ _ mm hmm
        omega
      | some s =>
        dsimp only at hmm
        have := findAtSkip_le rk s hay _ _ mm hmm
        omega
    · rename_i ac rk hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨mm, hmm, rfl⟩ := h
      show mm.start ≤ span.end
      unfold Leangrep.AhoCorasick.AhoCorasick.find at hmm
      split at hmm
      · have := tryFindFwd_le _ hay _ _ _ mm hmm
        omega
      · have := tryFindFwd_le _ hay _ _ _ mm hmm
        omega

/-- info: 'Leangrep.RegexAutomata.Hybrid.prefilter_find_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefilter_find_le

theorem ustart_prefix (nfa : NFA) (S : State) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hpre : nfa.PrefixShape) (hne : nfa.startAnchored ≠ nfa.startUnanchored)
    (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st) : nfa.prefixState ∈ S.decode.ids := by
  obtain ⟨st, rfl⟩ := hS
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st {} (Leangrep.RegexAutomata.Util.SparseSet.new nfa.states.size)
    (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches) (startState0 nfa nfa.startUnanchored st) hwf hsz hpre
    hnw rfl rfl rfl
  obtain ⟨X0, hX0, -⟩ := hpfx hne
  obtain ⟨-, hpst, -, -, -⟩ := hpre hne
  rw [hids]
  refine List.mem_filter.mpr ⟨by rw [hX0]; simp, ?_⟩
  simp [NFA.isCaptureState, hpst]

/-- info: 'Leangrep.RegexAutomata.Hybrid.ustart_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ustart_prefix


/-- `startW` at any position `k` (a copy of its proof with `input.start` replaced by `k`: `LookOk` is the premise at `k`). -/
theorem startWk (nfa : NFA) (input : Input) (k : Nat) (S : State) (new : List StateID) (LH : LookSet)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hOk : S.Ok nfa)
    (hlook : LookOk nfa input k S)
    (hnew : ∀ r, r ∈ new ↔ nfa.EpsReachL LH (fun _ => False) nfa.startUnanchored r)
    (hcl : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y → y ∈ new)
    (hids : S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false))
    (hLH : S.lookNeed.isEmpty = false → S.lookHave = LH) :
    ∃ W : List StateID,
      (∀ x, nfa.isCaptureState x = false → (x ∈ recomp nfa S (unitAt input.haystack k) ↔ x ∈ W)) ∧
      (∀ x ∈ W, ∀ y, nfa.EpsStep input.haystack input.haystackStart k x y → y ∈ W) ∧
      (∀ x ∈ W, nfa.EpsReach input.haystack input.haystackStart k (fun _ => False)
        nfa.startUnanchored x) := by
  obtain ⟨hnd, hlt, hsub, hcase⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hOk
  obtain ⟨hidlt, hneed⟩ := Ok_facts nfa S hOk hsz
  rcases hcase with ⟨he, hng'⟩ | ⟨hne1, hng2, hblk⟩
  · have hag : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y ↔
        nfa.EpsStep input.haystack input.haystackStart k x y := by
      intro x hx y
      by_cases hlk : ∃ l n, nfa.state x = .look l n
      · obtain ⟨l, n, hst⟩ := hlk
        have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
        have hxids : x ∈ S.decode.ids := by
          rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
        have hN : S.lookNeed.contains l = true := (hneed l).mpr ⟨x, hxids, n, hst⟩
        have hne : S.lookNeed.isEmpty = false := isEmpty_false_of_contains _ l hN
        have hng : ((lookAfter nfa S (unitAt input.haystack k)).subtract S.lookHave
            |>.intersect S.lookNeed).isEmpty = true := by
          rcases hng' with h' | h'
          · rw [hne] at h'; exact absurd h' (by simp)
          · exact h'
        have := epsStep_agree nfa input k S x y hOk hsz hsum hlook hxids hng
        rw [hLH hne] at this
        exact this
      · exact epsStepL_nolook nfa input.haystack input.haystackStart k _ x y
          (fun l n h => hlk ⟨l, n, h⟩)
    refine ⟨new, ?_, ?_, ?_⟩
    · intro x hx
      rw [he, hids, List.mem_filter]
      simp [hx]
    · intro x hx y hxy
      exact hcl x hx y ((hag x hx y).mpr hxy)
    · intro x hx
      exact epsReachL_toTrue nfa input.haystack input.haystackStart k LH new hcl
        (fun a ha b hab => (hag a ha b).mp hab) ((hnew x).mp hx) ((hnew _).mpr (.refl _ (fun h => h)))
  · have hlA : ∀ q l n, nfa.state q = .look l n →
        ((lookAfter nfa S (unitAt input.haystack k)).contains l = true ↔
          nfa.lookMatcher.matches l input.haystack k input.haystackStart = true) :=
      fun q l n h => hlook hne1 l (hsum q l n h)
    have hmono : ∀ l, LH.contains l = true →
        (lookAfter nfa S (unitAt input.haystack k)).contains l = true := by
      intro l hl
      exact lookAfter_mono nfa S _ l (by rw [hLH hne1]; exact hl)
    refine ⟨recomp nfa S (unitAt input.haystack k), fun x _ => Iff.rfl, ?_, ?_⟩
    · intro x hx y hxy
      exact hblk.closed (fun x hx => by simp at hx) x hx y
        ((epsStepL_iff nfa input.haystack input.haystackStart k _ x y hlA).mpr hxy)
    · intro x hx
      rcases hblk.reach x hx with h | ⟨r, hr, hre⟩
      · simp at h
      · have hrn : r ∈ new := by
          rw [hids] at hr; exact (List.mem_filter.mp hr).1
        have h1 := epsReachL_mono' hmono ((hnew r).mp hrn)
        exact (epsReachL_iff nfa input.haystack input.haystackStart k _ _ _ _ hlA).mp
          (epsReachL_trans' h1 hre)

theorem ustart_fresh (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S : State) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored)
    (hrep : Rep nfa input anch k S mat th rs) (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st) :
    ∀ t ∈ th, NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, k) (t.1, k) := by
  obtain ⟨st, rfl⟩ := hS
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st {} (Leangrep.RegexAutomata.Util.SparseSet.new nfa.states.size)
    (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches) (startState0 nfa nfa.startUnanchored st) hwf hsz hpre
    hnw rfl rfl rfl
  obtain ⟨W, hWa, hWb, hWc⟩ := startWk nfa input k _ new _ hwf hsz hsum hrep.ok hrep.look hnew hcl hids hLH
  intro t ht
  have h1 : t.1 ∈ (recomp nfa (startState0 nfa nfa.startUnanchored st) (unitAt input.haystack k)).filter
      (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
    rw [hrep.ids]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨hxr, hb⟩ := List.mem_filter.mp h1
  have hnp : nfa.isPrefixState t.1 = false := by simp at hb; exact hb.1
  have hcx : nfa.isCaptureState t.1 = false := by simp at hb; exact hb.2
  have hreach := hWc t.1 ((hWa t.1 hcx).mp hxr)
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · rw [hne]; exact hreach.toPath
  · obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
    have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hpst]; rfl
    have h1' := (isPrefixState_false_iff nfa t.1 hne).mp hnp
    rcases prefix_closure_true nfa input.haystack input.haystackStart k _ _ _ _ t.1 hsu hpe hreach with h | h | h
    · exact absurd h h1'.1
    · exact absurd h h1'.2
    · exact h.toPath

/-- info: 'Leangrep.RegexAutomata.Hybrid.ustart_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ustart_fresh

theorem jump_none (nfa : NFA) (input : Input) (anch : Bool) (pre : Util.Prefilter) (p0 k : Nat) (S : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false) (hv : input.ValidH)
    (hno : input.anchored = .no) (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored)
    (hskip : PrefilterSkipsH pre input (nfa.StartsH input)) (hp0 : input.start ≤ p0) (hpe : p0 ≤ input.end)
    (hk : p0 ≤ k ∧ k ≤ p0 + 1) (hrep : Rep nfa input anch k S none th rs)
    (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st)
    (hf : pre.find input.haystack ⟨p0, input.end⟩ = none) : FwdPost nfa input none := by
  have hfresh := ustart_fresh nfa input anch k S none th rs hwf hsz hpre hsum hrev hv hno hsa hanch hrep hS
  have hskip0 := hskip p0 hp0 hpe
  rw [hf] at hskip0
  dsimp only at hskip0
  have hrs : rs = none := by
    rcases hrep.record with ⟨-, h⟩ | ⟨r, p, e, h, -⟩
    · exact h
    · cases h
  have hnone : ∀ pid s e, ¬ nfa.InputMatchH input pid s e := by
    intro pid s e hm
    by_cases hs : p0 ≤ s
    · exact hskip0 s hs ⟨pid, e, hm⟩
    · have hanch' := NFA.anch_start hv hno hsa hanch hm
      by_cases hek : e < k
      · obtain ⟨r, hr, -⟩ := hrep.accounted pid s e hm hek
        rw [hrs] at hr; cases hr
      · obtain ⟨hs1, hend, hacc⟩ := hm
        rw [hno] at hacc
        obtain ⟨q, hq, p1, hu⟩ := match_cut nfa input pid s e k (by omega) (by omega) hend hacc
        rcases hrep.covers s q hs1 (by omega) hanch' hq p1 hu with ⟨s', hmem, -⟩ | ⟨r, hr, -⟩
        · obtain ⟨pid', e', he', m, hp, hm'⟩ := hu
          have hacc' : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid' k e' :=
            ⟨m, (hfresh (q, s') hmem).trans hp, hm'⟩
          exact hskip0 k hk.1 ⟨pid', e', hrep.pos_range.1, he', by rw [hno]; exact hacc'⟩
        · rw [hrs] at hr; cases hr
  refine ⟨fun _ => by simpa [NFA.HalfSpecH] using hnone, ?_⟩
  simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
  rintro ⟨pid, s, e, h⟩
  exact hnone pid s e h

/-- info: 'Leangrep.RegexAutomata.Hybrid.jump_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jump_none


theorem startRep (nfa : NFA) (input : Input) (anch : Bool) (k2 : Nat) (st : Start) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hv : input.ValidH) (hno : input.anchored = .no) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hk2 : input.start ≤ k2 ∧ k2 ≤ input.end)
    (hlook : LookOk nfa input k2 (startState0 nfa nfa.startUnanchored st))
    (hold : ∀ s q, input.start ≤ s → s < k2 → nfa.isCaptureState q = false →
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, k2) → nfa.Useful input q k2 → False)
    (hacc : ∀ pid s e, nfa.InputMatchH input pid s e → k2 ≤ e) :
    ∃ th, Rep nfa input anch k2 (startState0 nfa nfa.startUnanchored st) none th none := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  obtain ⟨S, hS⟩ : ∃ S, S = startState0 nfa nfa.startUnanchored st := ⟨_, rfl⟩
  rw [← hS] at hlook ⊢
  have hOk : S.Ok nfa := by
    rw [hS]; exact (startBuilder_spec nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hsl).2.2.1
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st {} (SparseSet.new nfa.states.size)
    (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches) S hwf hsz hpre hnw rfl rfl hS
  obtain ⟨W, hWa, hWb, hWc⟩ := startWk nfa input k2 S new _ hwf hsz hsum hOk hlook hnew hcl hids hLH
  obtain ⟨hnd, hlt, hsub, -⟩ := recomp_blocks nfa S (unitAt input.haystack k2) hwf hsz hOk
  have hsid_new : nfa.startUnanchored ∈ new := (hnew _).mpr (.refl _ (fun h => h))
  have hmemL : ∀ x, x ∈ (recomp nfa S (unitAt input.haystack k2)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) ↔
      x ∈ recomp nfa S (unitAt input.haystack k2) ∧ nfa.isPrefixState x = false ∧
        nfa.isCaptureState x = false := by
    intro x; rw [List.mem_filter]; simp
  have hp0 : ∀ x, x ∈ new → nfa.isCaptureState x = false → x ∈ recomp nfa S (unitAt input.haystack k2) := by
    intro x hx hc
    exact hsub x (by rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hc⟩)
  refine ⟨((recomp nfa S (unitAt input.haystack k2)).filter
      (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q)).map (fun x => (x, k2)), ?_⟩
  refine
    { pos_range := hk2
      ok := hOk
      ids := by simp [List.map_map, Function.comp_def]
      alive := ?_
      threads := ?_
      closed := ?_
      record := Or.inl ⟨rfl, rfl⟩
      covers := ?_
      look := hlook
      accounted := ?_
      prefix_last := ?_
      noprefix := fun _ h => by simp at h }
  · -- alive
    intro hanchF _
    have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
      intro h
      have : nfa.isAlwaysStartAnchored = true := by
        unfold NFA.isAlwaysStartAnchored; exact (stateID_beq_iff _ _).mpr h
      rw [hanch, this] at hanchF; exact absurd hanchF (by simp)
    obtain ⟨X0, hX0, -⟩ := hpfx hne
    obtain ⟨-, hpst, -, -, -⟩ := hpre hne
    rw [hids]
    refine List.mem_filter.mpr ⟨by rw [hX0]; simp, ?_⟩
    simp [NFA.isCaptureState, hpst]
  · -- threads
    refine ⟨List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Nat.le_refl _)), ?_⟩
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hxr, hnp, hcx⟩ := (hmemL x).mp hx
    refine ⟨hk2.1, Nat.le_refl _, ?_⟩
    have hreach := hWc x ((hWa x hcx).mp hxr)
    by_cases hne : nfa.startAnchored = nfa.startUnanchored
    · rw [hne]; exact hreach.toPath
    · obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
      have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hpst]; rfl
      have h1 := (isPrefixState_false_iff nfa x hne).mp hnp
      rcases prefix_closure_true nfa input.haystack input.haystackStart k2 _ _ _ _ x hsu hpe hreach with
        h | h | h
      · exact absurd h h1.1
      · exact absurd h h1.2
      · exact h.toPath
  · -- closed
    have hNc : ∀ x y, nfa.NcStep input.haystack input.haystackStart k2 x y → x ∈ W →
        x.asUsize < nfa.states.size → nfa.isPrefixState x = false →
        y ∈ W ∧ nfa.isCaptureState y = false ∧ nfa.isPrefixState y = false := by
      intro x y h
      induction h with
      | direct x y hst hy =>
        intro hx hlt' hnp
        have hy' := step_mem_succs nfa _ _ x y _ _ hst
        exact ⟨hWb x hx y hst, hy, succ_not_prefix' nfa x y hpre hlt' hnp hy'⟩
      | viaCap x c y hst hc t ih =>
        intro hx hlt' hnp
        have hc' := step_mem_succs nfa _ _ x c _ _ hst
        exact ih (hWb x hx c hst) (hwf.succs_lt x hlt' c hc') (succ_not_prefix' nfa x c hpre hlt' hnp hc')
    intro x hx y hxy
    rw [List.map_map] at hx ⊢
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨hxr, hnp, hcx⟩ := (hmemL x').mp hx'
    obtain ⟨hyW, hyc, hyp⟩ := hNc x' y hxy ((hWa x' hcx).mp hxr) (hlt _ hxr) hnp
    exact List.mem_map.mpr ⟨y, (hmemL y).mpr ⟨(hWa y hyc).mpr hyW, hyp, hyc⟩, rfl⟩
  · -- covers
    intro s q hs1 hs2 _ hcq hp hu
    by_cases hlt2 : s < k2
    · exact (hold s q hs1 hlt2 hcq hp hu).elim
    have hs : k2 = s := by omega
    subst hs
    have hreach : nfa.EpsReach input.haystack input.haystackStart k2 (fun _ => False) nfa.startUnanchored q := by
      by_cases hne : nfa.startAnchored = nfa.startUnanchored
      · rw [← hne]; exact hp.eps
      · obtain ⟨hsu, -⟩ := hpre hne
        refine .step _ nfa.startAnchored _ (fun h => h) ?_ hp.eps
        rw [NFA.epsStep_iff, hsu]; exact Or.inl rfl
    obtain ⟨z, hz, hzc, -, hzq⟩ := eps_first_noncap nfa input.haystack input.haystackStart k2 _ new hcl hreach
      hsid_new hcq
    have hzW : z ∈ W := (hWa z hzc).mp (hp0 z hz hzc)
    have hqW : q ∈ W := NFA.EpsReach.mem_of_closed hzq (fun x hx y hxy => hWb x hx y hxy) hzW
    have hqp : nfa.isPrefixState q = false := by
      by_cases hne : nfa.startAnchored = nfa.startUnanchored
      · exact isPrefixState_of_eq nfa hne q
      · exact path_not_prefix nfa input.haystack input.haystackStart k2 k2 q hwf hpre hne hp
    exact Or.inl ⟨k2, List.mem_map.mpr ⟨q, (hmemL q).mpr ⟨(hWa q hcq).mpr hqW, hqp, hcq⟩, rfl⟩, Nat.le_refl _⟩
  · -- accounted
    intro pid s e hm he
    exfalso
    have := hacc pid s e hm
    omega
  · -- prefix_last
    intro hne _
    obtain ⟨X0, hX0, -⟩ := hpfx hne
    obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
    have hcs : nfa.isCaptureState nfa.startUnanchored = false := by simp [NFA.isCaptureState, hsu]
    have hcp : nfa.isCaptureState nfa.prefixState = false := by simp [NFA.isCaptureState, hpst]
    have hnl : S.lookNeed.isEmpty = true → ∀ x ∈ new, ∀ l n, nfa.state x ≠ .look l n := by
      intro hlnE x hx l n hst
      have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
      have hxids : x ∈ S.decode.ids := by rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
      obtain ⟨-, hneed⟩ := Ok_facts nfa S hOk hsz
      have hN := (hneed l).mpr ⟨x, hxids, n, hst⟩
      have hNe := isEmpty_false_of_contains _ l hN
      rw [hlnE] at hNe; exact absurd hNe (by simp)
    have hids' : S.decode.ids = [] ++ nfa.startUnanchored :: (X0.filter (fun q => nfa.isCaptureState q = false) ++
        [nfa.prefixState]) := by
      rw [hids, hX0]; simp [List.filter_append, hcs, hcp]
    refine recomp_last nfa S _ [] _ hwf hsz hOk hpre hne hids' (List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩) ?_
    intro x hx
    have hxn : x ∈ new := by
      rw [hX0]
      rcases List.mem_append.mp hx with h | h
      · simp [(List.mem_filter.mp h).1]
      · simp at h; subst h; simp
    have h := (hnew x).mp hxn
    cases hl : S.lookNeed.isEmpty
    · rw [hLH hl]; exact h
    · exact epsReachL_nolook new hcl (hnl hl) h hsid_new

/-- info: 'Leangrep.RegexAutomata.Hybrid.startRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startRep

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17k2b1 (session 388): `epsilonClosure_agree`: the closure under two look sets that agree on the look states met -/

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem ecIn_agree (nfa : NFA) (L L' : LookSet) (s : Stack × SparseSet × StateID)
    (h : ∀ l n, nfa.state s.2.2 = .look l n → L.contains l = L'.contains l) : ecIn nfa L s = ecIn nfa L' s := by
  cases hst : nfa.state s.2.2 with
  | look l n => have := h l n hst; simp only [ecIn, hst, this]
  | _ => simp [ecIn, hst]

theorem ecIn_prL (nfa : NFA) (L : LookSet) (Pr : StateID → Prop)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL L x y → Pr y) (s : Stack × SparseSet × StateID)
    (h : InvP Pr s) :
    match ecIn nfa L s with | .done a => InvP Pr a | .yield a => InvP Pr a := by
  obtain ⟨hid, hit⟩ := h
  have step : ∀ y, nfa.EpsStepL L s.2.2 y → Pr y := fun y hy => hcl _ _ hid hy
  by_cases hc : (!(s.2.1.insert s.2.2).2) = true
  · simp only [ecIn, hc, ite_true]; exact ⟨hid, hit⟩
  · have hc' : (!(s.2.1.insert s.2.2).2) = false := by simpa using hc
    cases hst : nfa.state s.2.2 with
    | look l n =>
      cases hl : L.contains l
      · simp [ecIn, hc', hst, hl]; exact ⟨hid, hit⟩
      · simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst, hl, Bool.not_true]
        refine ⟨step n ?_, hit⟩
        unfold NFA.EpsStepL; rw [hst]; exact ⟨hl, rfl⟩
    | byteRange t | sparse t | fail | «match» p => simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]; exact ⟨hid, hit⟩
    | capture nx p g sl =>
      simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]
      refine ⟨step nx ?_, hit⟩
      unfold NFA.EpsStepL; rw [hst]
    | binaryUnion a b =>
      simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst]
      refine ⟨step a ?_, ?_⟩
      · unfold NFA.EpsStepL; rw [hst]; exact Or.inl rfl
      · intro x hx
        rw [Stack.push_items] at hx
        rcases Array.mem_push.mp hx with hx | rfl
        · exact hit x hx
        · exact step _ (by unfold NFA.EpsStepL; rw [hst]; exact Or.inr rfl)
    | union alts =>
      cases h0 : alts[0]? with
      | none => simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst, h0]; exact ⟨hid, hit⟩
      | some first =>
        simp only [ecIn, hc', Bool.false_eq_true, ite_false, hst, h0]
        have hmem : ∀ y ∈ alts, Pr y := fun y hy => step y (by
          unfold NFA.EpsStepL; rw [hst]; exact Array.mem_toList_iff.mpr hy)
        refine ⟨hmem first (Array.mem_of_getElem? h0), ?_⟩
        intro x hx
        rw [Stack.extend_items] at hx
        rcases Array.mem_append.mp hx with hx | hx
        · exact hit x hx
        · have : x ∈ alts.extract 1 := by simpa using hx
          rcases Array.mem_iff_getElem.mp this with ⟨i, hi, rfl⟩
          simp only [Array.getElem_extract]
          exact hmem _ (Array.getElem_mem _)

theorem ecInner_agree (nfa : NFA) (L L' : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (Pr : StateID → Prop) (hcl : ∀ x y, Pr x → nfa.EpsStepL L x y → Pr y)
    (hag : ∀ x l n, Pr x → nfa.state x = .look l n → L.contains l = L'.contains l)
    (st0 : Stack × SparseSet × StateID) (h0 : CongRel nfa.states.size st0 st0) (hp : InvP Pr st0) :
    ecInner nfa L st0 = ecInner nfa L' st0 ∧ CongRel nfa.states.size (ecInner nfa L st0) (ecInner nfa L st0) ∧
      InvP Pr (ecInner nfa L st0) := by
  have := loop_eq2 (fun s' s : Stack × SparseSet × StateID => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s => CongRel nfa.states.size s s ∧ InvP Pr s)
    (fun _ s => ecIn nfa L s) (fun _ s => ecIn nfa L' s) ?_ st0 ⟨h0, hp⟩
  · exact ⟨this.1, this.2.1, this.2.2⟩
  rintro s ⟨hc, hip⟩
  refine ⟨ecIn_agree nfa L L' s (fun l n hst => hag _ l n hip.1 hst), ?_⟩
  have hpr := ecIn_prL nfa L Pr hcl s hip
  have hlenle := hc.wf.2.2.1
  rcases ecIn_congr nfa L hwf hsz s s hc with ⟨a, b, h1, h2, hab, _⟩ | ⟨a, b, h1, h2, hab, hlen⟩
  · rw [h1] at hpr ⊢
    rw [h1] at h2; cases h2
    exact ⟨hab, hpr⟩
  · rw [h1] at hpr ⊢
    rw [h1] at h2; cases h2
    have := hab.wf.2.2.1
    exact ⟨⟨hab, hpr⟩, by omega⟩

theorem ecOut_agree (nfa : NFA) (L L' : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (Pr : StateID → Prop) (hcl : ∀ x y, Pr x → nfa.EpsStepL L x y → Pr y)
    (hag : ∀ x l n, Pr x → nfa.state x = .look l n → L.contains l = L'.contains l)
    (s : Stack × SparseSet) (hc : CongRelO nfa.states.size s s) (hp : ∀ x ∈ s.1.items, Pr x) :
    ecOut nfa L s = ecOut nfa L' s ∧
      match ecOut nfa L s with
      | .done a => CongRelO nfa.states.size a a ∧ ∀ x ∈ a.1.items, Pr x
      | .yield a => (CongRelO nfa.states.size a a ∧ ∀ x ∈ a.1.items, Pr x) ∧
          Prod.Lex (· < ·) (· < ·) (nfa.states.size - a.2.len, a.1.items.size)
            (nfa.states.size - s.2.len, s.1.items.size) := by
  obtain ⟨stk, set⟩ := s
  obtain ⟨hit, hlt, hw, hw', hm⟩ := hc
  dsimp only at hit hlt hw hw' hm hp ⊢
  by_cases hh : stk.items.size > 0
  · have hc0 : CongRel nfa.states.size (stk.pop, set, stk.items[stk.items.size - 1])
        (stk.pop, set, stk.items[stk.items.size - 1]) :=
      ⟨rfl, fun x hx => hlt x (mem_of_mem_pop' _ x hx), hw, hw, rfl, rfl, hlt _ (Array.getElem_mem _)⟩
    have hp0 : InvP Pr (stk.pop, set, stk.items[stk.items.size - 1]) :=
      ⟨hp _ (Array.getElem_mem _), fun x hx => hp x (mem_of_mem_pop' _ x hx)⟩
    obtain ⟨he, hr, hip⟩ := ecInner_agree nfa L L' hwf hsz Pr hcl hag _ hc0 hp0
    have e1 : ecOut nfa L (stk, set) = .yield ((ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).1,
        (ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).2.1) := by simp [ecOut, hh]
    have e2 : ecOut nfa L' (stk, set) = .yield ((ecInner nfa L' (stk.pop, set, stk.items[stk.items.size - 1])).1,
        (ecInner nfa L' (stk.pop, set, stk.items[stk.items.size - 1])).2.1) := by simp [ecOut, hh]
    refine ⟨by rw [e1, e2, he], ?_⟩
    rw [e1]
    obtain ⟨hit', hlt', hw1, hw2, hm', _, _⟩ := hr
    refine ⟨⟨⟨hit', hlt', hw1, hw1, rfl⟩, hip.2⟩, ?_⟩
    rcases ecOut_congr nfa L hwf hsz (stk, set) (stk, set) ⟨hit, hlt, hw, hw', hm⟩ with
      ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab, hlex⟩
    · rw [e1] at h1; cases h1
    · rw [e1] at h1; cases h1; exact hlex
  · have e1 : ecOut nfa L (stk, set) = .done (stk, set) := by simp [ecOut, hh]
    have e2 : ecOut nfa L' (stk, set) = .done (stk, set) := by simp [ecOut, hh]
    refine ⟨by rw [e1, e2], ?_⟩
    rw [e1]
    exact ⟨⟨hit, hlt, hw, hw', hm⟩, hp⟩

/-- `epsilonClosure` under two look sets that agree on the look states of a set `Pr` that holds of `sid` and is closed
under the first set's steps: the same set and stack (so the same members in the same order). -/
theorem epsilonClosure_agree (nfa : NFA) (L L' : LookSet) (stack : Stack) (set : SparseSet) (sid : StateID)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hset : set.Wf nfa.states.size)
    (hstack : stack.items = #[]) (hsid : sid.asUsize < nfa.states.size) (Pr : StateID → Prop) (hs : Pr sid)
    (hcl : ∀ x y, Pr x → nfa.EpsStepL L x y → Pr y)
    (hag : ∀ x l n, Pr x → nfa.state x = .look l n → L.contains l = L'.contains l) :
    epsilonClosure nfa sid L stack set = epsilonClosure nfa sid L' stack set := by
  rw [epsilonClosure_eq, epsilonClosure_eq]
  by_cases he : (!(nfa.state sid).isEpsilon) = true
  · simp only [he, ite_true]
  · simp only [he]
    have := loop_eq2 (fun s' s : Stack × SparseSet => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size))
      (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
        (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (fun s => CongRelO nfa.states.size s s ∧ ∀ x ∈ s.1.items, Pr x)
      (fun _ s => ecOut nfa L s) (fun _ s => ecOut nfa L' s) ?_ (stack.push sid, set)
      ⟨⟨by simp [Stack.push_items, hstack],
        fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hsid,
        hset, hset, rfl⟩,
        fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hs⟩
    · exact this.1
    rintro s ⟨hc, hp⟩
    obtain ⟨he, hm⟩ := ecOut_agree nfa L L' hwf hsz Pr hcl hag s hc hp
    refine ⟨he, ?_⟩
    revert hm
    cases ecOut nfa L s <;> exact id

/-- info: 'Leangrep.RegexAutomata.Hybrid.epsilonClosure_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms epsilonClosure_agree

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17k2b1 (session 389): the capture-chain lemma `ec_skip_captures` (the filtered `recomp_start_eq` waits for P20.17k2b12) -/

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-- The test of "not the state `c`", as a predicate for `List.filter`. -/
def nec (c : StateID) : StateID → Bool := fun q => !(q == c)

theorem nec_iff (c q : StateID) : nec c q = true ↔ q ≠ c := by
  unfold nec
  constructor
  · intro h hq
    subst hq
    have : (q == q) = true := StateID.beq_iff.mpr rfl
    simp [this] at h
  · intro h
    cases hb : (q == c)
    · rfl
    · exact absurd (StateID.beq_iff.mp hb) h

theorem mem_filter_nec {c q : StateID} {m : List StateID} : q ∈ m.filter (nec c) ↔ q ∈ m ∧ q ≠ c := by
  simp [List.mem_filter, nec_iff]

theorem skew_mem {c q : StateID} {m0 m1 : List StateID} (h : m1.filter (nec c) = m0.filter (nec c)) (hq : q ≠ c) :
    q ∈ m1 ↔ q ∈ m0 := by
  have := congrArg (fun l => q ∈ l) h
  simp only [eq_iff_iff, mem_filter_nec] at this
  exact ⟨fun h1 => (this.mp ⟨h1, hq⟩).1, fun h0 => (this.mpr ⟨h0, hq⟩).1⟩

/-- Two runs of the closure's inner loop whose sets differ by one capture state `c`: the second set has it, the first
has not yet, but has its successor `nx` (or the state in hand is `nx`). -/
structure SkewI (cap : Nat) (c nx : StateID) (s s' : Stack × SparseSet × StateID) : Prop where
  items : s.1.items = s'.1.items
  lt_items : ∀ x ∈ s.1.items, x.asUsize < cap
  wf : s.2.1.Wf cap
  wf' : s'.2.1.Wf cap
  id_eq : s.2.2 = s'.2.2
  id_lt : s.2.2.asUsize < cap
  mem : (SparseSet.members s'.2.1).filter (nec c) = (SparseSet.members s.2.1).filter (nec c)
  hc : c ∈ SparseSet.members s'.2.1
  hnx : c ∈ SparseSet.members s.2.1 ∨ nx ∈ SparseSet.members s.2.1 ∨ (s.2.2 = nx ∧ nx ≠ c)

/-- What two such runs end in (the state in hand is dropped). -/
structure SkewQ (cap : Nat) (c nx : StateID) (a b : Stack × SparseSet × StateID) : Prop where
  items : a.1.items = b.1.items
  lt_items : ∀ x ∈ a.1.items, x.asUsize < cap
  wf : a.2.1.Wf cap
  wf' : b.2.1.Wf cap
  mem : (SparseSet.members b.2.1).filter (nec c) = (SparseSet.members a.2.1).filter (nec c)
  hc : c ∈ SparseSet.members b.2.1
  hnx : c ∈ SparseSet.members a.2.1 ∨ nx ∈ SparseSet.members a.2.1

theorem ecIn_skew (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (c nx : StateID) (hcap : ∃ p g sl, nfa.state c = .capture nx p g sl)
    (s s' : Stack × SparseSet × StateID) (h : SkewI nfa.states.size c nx s s') :
    (∃ a b, ecIn nfa L s = .done a ∧ ecIn nfa L s' = .done b ∧ SkewQ nfa.states.size c nx a b ∧
      ((a.2.1.len = s.2.1.len ∧ a.1.items = s.1.items) ∨ s.2.1.len < a.2.1.len)) ∨
    (∃ a b, ecIn nfa L s = .yield a ∧ ecIn nfa L s' = .yield b ∧ SkewI nfa.states.size c nx a b ∧
      s.2.1.len < a.2.1.len) ∨
    (∃ a b, ecIn nfa L s = .yield a ∧ ecIn nfa L s' = .done b ∧
      SkewQ nfa.states.size c nx (ecInner nfa L a) b ∧ s.2.1.len < (ecInner nfa L a).2.1.len) := by
  obtain ⟨stk, S0, id⟩ := s
  obtain ⟨stk', S1, id'⟩ := s'
  obtain ⟨hit, hlt, hw, hw', hide, hidlt, hmem, hc, hnx⟩ := h
  dsimp only at hit hlt hw hw' hide hidlt hmem hc hnx
  subst hide
  by_cases hic : id = c
  · subst hic
    have hc1 : S1.contains id = true := (SparseSet.contains_iff hw' id).mpr hc
    by_cases hc0 : S0.contains id = true
    · left
      have hc0' := (SparseSet.contains_iff hw id).mp hc0
      simp only [ecIn, insert_old _ _ hc0, insert_old _ _ hc1]
      exact ⟨_, _, rfl, rfl, ⟨hit, hlt, hw, hw', hmem, hc, Or.inl hc0'⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have hc0' : S0.contains id = false := by simpa using hc0
      have hnm : id ∉ SparseSet.members S0 := fun h => hc0 ((SparseSet.contains_iff hw id).mpr h)
      obtain ⟨hwa, hma⟩ := SparseSet.add_wf hw hsz hidlt hnm
      have hnx0 : nx ∈ SparseSet.members S0 := by
        rcases hnx with h | h | ⟨h1, h2⟩
        · exact absurd h hnm
        · exact h
        · exact absurd h1.symm h2
      obtain ⟨p, g, sl, hst⟩ := hcap
      have hlen : (S0.add id).len = S0.len + 1 := by
        have := congrArg List.length hma
        simpa [SparseSet.length_members] using this
      right; right
      have e1 : ecIn nfa L (stk, S0, id) = .yield (stk, S0.add id, nx) := by
        rw [ecIn_new _ _ _ _ _ hc0']
        simp [ecNew, hst]
      have e2 : ecIn nfa L (stk', S1, id) = .done (stk', S1, id) := by
        simp only [ecIn, insert_old _ _ hc1]; simp
      have hnxc : (S0.add id).contains nx = true :=
        (SparseSet.contains_iff hwa nx).mpr (by rw [hma]; exact List.mem_append_left _ hnx0)
      have e3 : ecInner nfa L (stk, S0.add id, nx) = (stk, S0.add id, nx) := by
        apply ecInner_done
        simp only [ecIn, insert_old _ _ hnxc]; simp
      refine ⟨_, _, e1, e2, ?_, ?_⟩
      · rw [e1] at *
        simp only [e3]
        refine ⟨hit, hlt, hwa, hw', ?_, hc, Or.inl (by rw [hma]; simp)⟩
        have hself : (id == id) = true := StateID.beq_iff.mpr rfl
        rw [hma, hmem]
        simp [List.filter_append, nec, hself]
      · simp only [e3]; omega
  · have hcc : S0.contains id = S1.contains id := by
      apply Bool.eq_iff_iff.mpr
      rw [SparseSet.contains_iff hw, SparseSet.contains_iff hw']
      exact (skew_mem hmem hic).symm
    by_cases hc0 : S0.contains id = true
    · have hc1 : S1.contains id = true := by rw [← hcc]; exact hc0
      left
      have hc0' := (SparseSet.contains_iff hw id).mp hc0
      simp only [ecIn, insert_old _ _ hc0, insert_old _ _ hc1]
      refine ⟨_, _, rfl, rfl, ⟨hit, hlt, hw, hw', hmem, hc, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
      rcases hnx with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (h1 ▸ hc0')
    · have hc0' : S0.contains id = false := by simpa using hc0
      have hc1' : S1.contains id = false := by rw [← hcc]; exact hc0'
      have hnm : id ∉ SparseSet.members S0 := fun h => hc0 ((SparseSet.contains_iff hw id).mpr h)
      have hnm' : id ∉ SparseSet.members S1 := fun h => by
        have := (SparseSet.contains_iff hw' id).mpr h; rw [hc1'] at this; cases this
      obtain ⟨hwa, hma⟩ := SparseSet.add_wf hw hsz hidlt hnm
      obtain ⟨hwa', hma'⟩ := SparseSet.add_wf hw' hsz hidlt hnm'
      have hlen : (S0.add id).len = S0.len + 1 := by
        have := congrArg List.length hma
        simpa [SparseSet.length_members] using this
      have hmem2 : (SparseSet.members (S1.add id)).filter (nec c) = (SparseSet.members (S0.add id)).filter (nec c) := by
        rw [hma, hma', List.filter_append, List.filter_append, hmem]
      have hc2 : c ∈ SparseSet.members (S1.add id) := by rw [hma']; exact List.mem_append_left _ hc
      have hnx2 : c ∈ SparseSet.members (S0.add id) ∨ nx ∈ SparseSet.members (S0.add id) := by
        rw [hma]
        rcases hnx with h | h | ⟨h1, h2⟩
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr (List.mem_append_left _ h)
        · exact Or.inr (by rw [← h1]; simp)
      rw [ecIn_new _ _ _ _ _ hc0', ecIn_new _ _ _ _ _ hc1']
      rcases ecNew_congr nfa L hwf stk stk' (S0.add id) (S1.add id) id hidlt hit hlt with
        ⟨h1, h2⟩ | ⟨stk2, stk2', nx', h1, h2, hit2, hlt2, hnx'⟩
      · left
        rw [h1, h2]
        exact ⟨_, _, rfl, rfl, ⟨hit, hlt, hwa, hwa', hmem2, hc2, hnx2⟩, Or.inr (by simp only [hlen]; omega)⟩
      · right; left
        rw [h1, h2]
        exact ⟨_, _, rfl, rfl, ⟨hit2, hlt2, hwa, hwa', rfl, hnx', hmem2, hc2, hnx2.elim Or.inl (fun h => Or.inr (Or.inl h))⟩, by simp only [hlen]; omega⟩

/-- `loop_rel` with a third kind of turn: the first run goes on and the second stops. -/
theorem loop_rel3 {σ : Type} (r : σ → σ → Prop) (hr : WellFounded r) (R Q : σ → σ → Prop)
    (F : Unit → σ → Id (ForInStep σ))
    (hF : ∀ s s', R s s' →
      (∃ a b, F () s = .done a ∧ F () s' = .done b ∧ Q a b) ∨
      (∃ a b, F () s = .yield a ∧ F () s' = .yield b ∧ R a b ∧ r a s) ∨
      (∃ a b, F () s = .yield a ∧ F () s' = .done b ∧ Q (forIn (m := Id) Lean.Loop.mk a F) b)) :
    ∀ b b', R b b' → Q (forIn (m := Id) Lean.Loop.mk b F) (forIn (m := Id) Lean.Loop.mk b' F) := by
  intro b
  induction b using hr.induction with
  | _ b ih =>
  intro b' hb
  simp only [ForIn.forIn]
  rw [Lean.Loop.forIn_eq_of_monadTail, Lean.Loop.forIn_eq_of_monadTail]
  rcases hF b b' hb with ⟨a, c, h1, h2, hq⟩ | ⟨a, c, h1, h2, hR, hrr⟩ | ⟨a, c, h1, h2, hq⟩
  · rw [h1, h2]; exact hq
  · rw [h1, h2]; exact ih a hrr c hR
  · rw [h1, h2]; exact hq

theorem ecInner_skew (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (c nx : StateID) (hcap : ∃ p g sl, nfa.state c = .capture nx p g sl)
    (st0 st0' : Stack × SparseSet × StateID) (h0 : SkewI nfa.states.size c nx st0 st0') :
    SkewQ nfa.states.size c nx (ecInner nfa L st0) (ecInner nfa L st0') ∧
      (((ecInner nfa L st0).2.1.len = st0.2.1.len ∧ (ecInner nfa L st0).1.items = st0.1.items) ∨
        st0.2.1.len < (ecInner nfa L st0).2.1.len) := by
  let rel : Stack × SparseSet × StateID → Prop := fun s =>
    (s.2.1.len = st0.2.1.len ∧ s.1.items = st0.1.items) ∨ st0.2.1.len < s.2.1.len
  have := loop_rel3 (fun s' s : Stack × SparseSet × StateID => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s s' => SkewI nfa.states.size c nx s s' ∧ rel s)
    (fun s s' => SkewQ nfa.states.size c nx s s' ∧ rel s)
    (fun _ s => ecIn nfa L s) ?_ st0 st0' ⟨h0, Or.inl ⟨rfl, rfl⟩⟩
  · exact this
  rintro s s' ⟨hc, hrel⟩
  have hlenle := hc.wf.2.2.1
  rcases ecIn_skew nfa L hwf hsz c nx hcap s s' hc with ⟨a, b, h1, h2, hab, hp⟩ | ⟨a, b, h1, h2, hab, hp⟩ |
    ⟨a, b, h1, h2, hab, hp⟩
  · left
    refine ⟨a, b, h1, h2, hab, ?_⟩
    simp only [rel] at hrel ⊢
    rcases hrel with ⟨ha, hb⟩ | hrel <;> rcases hp with ⟨hc, hd⟩ | h3 <;>
      first | omega | (left; exact ⟨by omega, by rw [hd, hb]⟩)
  · right; left
    have := hab.wf.2.2.1
    refine ⟨a, b, h1, h2, ⟨hab, ?_⟩, by omega⟩
    simp only [rel] at hrel ⊢
    right; omega
  · right; right
    refine ⟨a, b, h1, h2, ⟨hab, ?_⟩⟩
    show rel (ecInner nfa L a)
    simp only [rel] at hrel ⊢
    right
    rcases hrel with ⟨ha, hb⟩ | hrel <;> omega

/-- The outer loop of two such runs. -/
structure SkewO (cap : Nat) (c nx : StateID) (s s' : Stack × SparseSet) : Prop where
  items : s.1.items = s'.1.items
  lt_items : ∀ x ∈ s.1.items, x.asUsize < cap
  wf : s.2.Wf cap
  wf' : s'.2.Wf cap
  mem : (SparseSet.members s'.2).filter (nec c) = (SparseSet.members s.2).filter (nec c)
  hc : c ∈ SparseSet.members s'.2
  hnx : c ∈ SparseSet.members s.2 ∨ nx ∈ SparseSet.members s.2 ∨ (s.1.items = #[nx] ∧ nx ≠ c)

theorem ecOut_skew (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (c nx : StateID) (hcap : ∃ p g sl, nfa.state c = .capture nx p g sl)
    (s s' : Stack × SparseSet) (h : SkewO nfa.states.size c nx s s') :
    (∃ a b, ecOut nfa L s = .done a ∧ ecOut nfa L s' = .done b ∧ SkewO nfa.states.size c nx a b) ∨
    (∃ a b, ecOut nfa L s = .yield a ∧ ecOut nfa L s' = .yield b ∧ SkewO nfa.states.size c nx a b ∧
      Prod.Lex (· < ·) (· < ·) (nfa.states.size - a.2.len, a.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size)) := by
  obtain ⟨stk, set⟩ := s
  obtain ⟨stk', set'⟩ := s'
  obtain ⟨hit, hlt, hw, hw', hm, hc, hnx⟩ := h
  dsimp only at hit hlt hw hw' hm hc hnx
  by_cases hh : stk.items.size > 0
  · have hh' : stk'.items.size > 0 := by rw [← hit]; exact hh
    have htop : stk.items[stk.items.size - 1] = stk'.items[stk'.items.size - 1] := by
      simp only [hit]
    have hne : stk.items.size ≠ 0 := by omega
    simp only [ecOut, hh, hh', dite_true]
    rw [← htop]
    have hc0 : SkewI nfa.states.size c nx (stk.pop, set, stk.items[stk.items.size - 1])
        (stk'.pop, set', stk.items[stk.items.size - 1]) := by
      refine ⟨by simp only [Stack.pop_items, hit], fun x hx => hlt x (mem_of_mem_pop' _ x hx), hw, hw', rfl,
        hlt _ (Array.getElem_mem _), hm, hc, ?_⟩
      rcases hnx with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨?_, h2⟩)
        simp only [h1]; rfl
    obtain ⟨hr, hp⟩ := ecInner_skew nfa L hwf hsz c nx hcap _ _ hc0
    right
    refine ⟨_, _, rfl, rfl, ⟨hr.items, hr.lt_items, hr.wf, hr.wf', hr.mem, hr.hc,
      hr.hnx.elim Or.inl (fun h => Or.inr (Or.inl h))⟩, ?_⟩
    have hle := hw.2.2.1
    have hle' := hr.wf.2.2.1
    rw [Prod.lex_def]
    simp only [Stack.pop_items] at hp ⊢
    rcases hp with ⟨ha, hb⟩ | hlt
    · right; refine ⟨by omega, ?_⟩; rw [hb]; simp; omega
    · left; omega
  · have hh' : ¬ stk'.items.size > 0 := by rw [← hit]; exact hh
    left
    simp only [ecOut, hh, hh', dite_false]
    refine ⟨_, _, rfl, rfl, ⟨hit, hlt, hw, hw', hm, hc, hnx⟩⟩

/-- The closure from the same state `sid`, with an empty stack, from two sets that differ by one capture state `c`
(the second has it, the first has its successor `nx`, or `sid` is `nx`): the same members apart from `c`. -/
theorem ec_skew (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (c nx : StateID) (hcap : ∃ p g sl, nfa.state c = .capture nx p g sl) (stack : Stack)
    (hstack : stack.items = #[]) (S0 S1 : SparseSet) (hw : S0.Wf nfa.states.size) (hw' : S1.Wf nfa.states.size)
    (hmem : (SparseSet.members S1).filter (nec c) = (SparseSet.members S0).filter (nec c))
    (hc : c ∈ SparseSet.members S1) (sid : StateID) (hsid : sid.asUsize < nfa.states.size)
    (hnx : c ∈ SparseSet.members S0 ∨ nx ∈ SparseSet.members S0 ∨ (sid = nx ∧ nx ≠ c)) :
    (SparseSet.members (epsilonClosure nfa sid L stack S1).2).filter (nec c) =
      (SparseSet.members (epsilonClosure nfa sid L stack S0).2).filter (nec c) := by
  rw [epsilonClosure_eq, epsilonClosure_eq]
  by_cases he : (!(nfa.state sid).isEpsilon) = true
  · simp only [he, ite_true]
    have hsc : sid ≠ c := by
      rintro rfl
      obtain ⟨p, g, sl, hst⟩ := hcap
      simp [hst, Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon] at he
    by_cases h0 : S0.contains sid = true
    · have h1 : S1.contains sid = true := by
        rw [SparseSet.contains_iff hw', skew_mem hmem hsc]; exact (SparseSet.contains_iff hw sid).mp h0
      simp only [insert_old _ _ h0, insert_old _ _ h1]
      exact hmem
    · have h0' : S0.contains sid = false := by simpa using h0
      have h1' : S1.contains sid = false := by
        cases h : S1.contains sid
        · rfl
        · exfalso; apply h0
          rw [SparseSet.contains_iff hw, ← skew_mem hmem hsc]; exact (SparseSet.contains_iff hw' sid).mp h
      have hnm : sid ∉ SparseSet.members S0 := fun h => h0 ((SparseSet.contains_iff hw sid).mpr h)
      have hnm' : sid ∉ SparseSet.members S1 := fun h => by
        have := (SparseSet.contains_iff hw' sid).mpr h; rw [h1'] at this; cases this
      obtain ⟨_, hma⟩ := SparseSet.add_wf hw hsz hsid hnm
      obtain ⟨_, hma'⟩ := SparseSet.add_wf hw' hsz hsid hnm'
      simp only [insert_new _ _ h0', insert_new _ _ h1', hma, hma', List.filter_append, hmem]
  · simp only [he]
    have := loop_rel (fun s' s : Stack × SparseSet => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size))
      (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
        (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (fun s s' => SkewO nfa.states.size c nx s s') (fun s s' => SkewO nfa.states.size c nx s s')
      (fun _ s => ecOut nfa L s) ?_ (stack.push sid, S0) (stack.push sid, S1)
      ⟨by simp [Stack.push_items], fun x hx => by
          simp only [Stack.push_items, hstack] at hx
          have : x = sid := by simpa using hx
          subst this; exact hsid, hw, hw', hmem, hc, ?_⟩
    · exact this.mem
    · intro s s' h
      rcases ecOut_skew nfa L hwf hsz c nx hcap s s' h with ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab, hlex⟩
      · left; exact ⟨a, b, h1, h2, hab⟩
      · right; exact ⟨a, b, h1, h2, hab, hlex⟩
    · rcases hnx with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨by simp [Stack.push_items, hstack, h1], h2⟩)

theorem cap_lt (nfa : NFA) (c nx : StateID) (p g sl) (h : nfa.state c = .capture nx p g sl) :
    c.asUsize < nfa.states.size := by
  refine Classical.byContradiction fun hn => ?_
  unfold NFA.state at h
  rw [getElem!_neg nfa.states c.asUsize hn] at h
  cases h

theorem stack_reserve_items (s : Stack) (n : Nat) : (s.reserve n).items = s.items := by
  unfold Stack.reserve; split <;> rfl

theorem stack_pop_push (s : Stack) (a b : StateID) : (s.push a).pop = (s.push b).pop := by
  simp [Stack.push, Stack.pop]

theorem ecOut_push (nfa : NFA) (L : LookSet) (stk : Stack) (set : SparseSet) (x : StateID) :
    ecOut nfa L (stk.push x, set) = .yield ((ecInner nfa L ((stk.push x).pop, set, x)).1,
      (ecInner nfa L ((stk.push x).pop, set, x)).2.1) := by
  have hs : 0 < (stk.push x).items.size := by simp [Stack.push, Array.size_push]
  have hl : (stk.push x).items[(stk.push x).items.size - 1] = x := by
    simp [Stack.push]
  simp only [ecOut, gt_iff_lt, hs, dite_true, hl]

theorem ecIn_nonEps (nfa : NFA) (L : LookSet) (stk : Stack) (S : SparseSet) (id : StateID)
    (h : (!(nfa.state id).isEpsilon) = true) :
    ecIn nfa L (stk, S, id) = .done (stk, (S.insert id).1, id) := by
  cases hst : nfa.state id <;> simp [hst, Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon] at h <;>
    simp [ecIn, hst]

theorem ecCap_gen (nfa : NFA) (L : LookSet) (c nx : StateID) (p : PatternID) (g sl : SmallIndex)
    (hst : nfa.state c = .capture nx p g sl) (stack : Stack) (hstack : stack.items = #[]) (set : SparseSet)
    (hc : c ∉ SparseSet.members set) (hw : set.Wf nfa.states.size) :
    (epsilonClosure nfa c L stack set).2 = (epsilonClosure nfa nx L stack (set.insert c).1).2 := by
  have hc0 : set.contains c = false := by
    cases h : set.contains c
    · rfl
    · exact absurd ((SparseSet.contains_iff hw c).mp h) hc
  have hce : (!(nfa.state c).isEpsilon) = false := by
    simp [hst, Leangrep.RegexAutomata.Nfa.Thompson.State.isEpsilon]
  rw [epsilonClosure_eq nfa c, epsilonClosure_eq nfa nx, hce, insert_new _ _ hc0]
  simp only [Bool.false_eq_true, ite_false]
  rw [loop_step, ecOut_push]
  have e1 : ecInner nfa L ((stack.push c).pop, set, c) = ecInner nfa L ((stack.push c).pop, set.add c, nx) := by
    apply ecInner_yield
    rw [ecIn_new _ _ _ _ _ hc0]
    simp [ecNew, hst]
  rw [e1]
  by_cases hne : (!(nfa.state nx).isEpsilon) = true
  · simp only [hne, ite_true]
    have e2 : ecInner nfa L ((stack.push c).pop, set.add c, nx) =
        ((stack.push c).pop, ((set.add c).insert nx).1, nx) := by
      apply ecInner_done; exact ecIn_nonEps nfa L _ _ _ hne
    rw [e2]
    simp only
    rw [loop_step]
    have : ¬ ((stack.push c).pop.items.size > 0) := by
      simp [Stack.push, Stack.pop, stack_reserve_items, hstack]
    simp [ecOut, this]
  · simp only [hne, Bool.false_eq_true, ite_false]
    rw [loop_step (fun _ s => ecOut nfa L s) (stack.push nx, set.add c), ecOut_push, stack_pop_push stack nx c]

/-- A chain of capture states from `c` to the first state `f` that is not one: `C` are the capture states passed. -/
inductive CapPath (nfa : NFA) : StateID → List StateID → StateID → Prop
  | stop (f : StateID) (hf : nfa.isCaptureState f = false) : CapPath nfa f [] f
  | cap (c nx : StateID) (C : List StateID) (f : StateID)
      (h : ∃ p g sl, nfa.state c = .capture nx p g sl) (t : CapPath nfa nx C f) : CapPath nfa c (c :: C) f

theorem capture_isCapture (nfa : NFA) (c nx : StateID) (h : ∃ p g sl, nfa.state c = .capture nx p g sl) :
    nfa.isCaptureState c = true := by
  obtain ⟨p, g, sl, hs⟩ := h
  simp [NFA.isCaptureState, hs]

theorem CapPath.det {nfa : NFA} {a : StateID} {C : List StateID} {f : StateID} (h : CapPath nfa a C f) :
    ∀ {C' f'}, CapPath nfa a C' f' → C = C' ∧ f = f' := by
  induction h with
  | stop f hf =>
    intro C' f' h'
    cases h' with
    | stop _ _ => exact ⟨rfl, rfl⟩
    | cap c nx C f h t => have := capture_isCapture nfa _ nx h; rw [this] at hf; cases hf
  | cap c nx C f h t ih =>
    intro C' f' h'
    cases h' with
    | stop _ hf => have := capture_isCapture nfa _ nx h; rw [this] at hf; cases hf
    | cap _ nx' C2 _ h2 t2 =>
      obtain ⟨p, g, sl, hs⟩ := h
      obtain ⟨p', g', sl', hs'⟩ := h2
      rw [hs] at hs'
      cases hs'
      obtain ⟨e1, e2⟩ := ih t2
      exact ⟨by rw [e1], e2⟩

theorem CapPath.split {nfa : NFA} {a : StateID} {C : List StateID} {f : StateID} (h : CapPath nfa a C f)
    {x : StateID} (hx : x ∈ C) : ∃ P T, C = P ++ x :: T ∧ CapPath nfa x (x :: T) f := by
  induction h with
  | stop f hf => cases hx
  | cap c nx C f hc t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[], C, rfl, CapPath.cap _ nx C f hc t⟩
    · obtain ⟨P, T, hC, hp⟩ := ih hx
      exact ⟨c :: P, T, by rw [hC]; rfl, hp⟩

theorem CapPath.nodup {nfa : NFA} {a : StateID} {C : List StateID} {f : StateID} (h : CapPath nfa a C f) :
    C.Nodup := by
  induction h with
  | stop f hf => exact List.nodup_nil
  | cap c nx C f hc t ih =>
    refine List.nodup_cons.mpr ⟨fun hcC => ?_, ih⟩
    obtain ⟨P, T, hC, hp⟩ := t.split hcC
    have hh := CapPath.cap c nx C f hc t
    obtain ⟨e1, -⟩ := hh.det hp
    have e2 : C = T := List.cons.inj e1 |>.2
    have := congrArg List.length hC
    simp [← e2] at this
    omega

theorem CapPath.lt {nfa : NFA} (hw : nfa.WF) {a : StateID} {C : List StateID}
    {f : StateID} (h : CapPath nfa a C f) :
    a.asUsize < nfa.states.size → (∀ x ∈ C, x.asUsize < nfa.states.size) ∧ f.asUsize < nfa.states.size := by
  induction h with
  | stop f hf => intro ha; exact ⟨nofun, ha⟩
  | cap c nx C f hc t ih =>
    intro ha
    obtain ⟨p, g, sl, hs⟩ := hc
    have hnx : nx.asUsize < nfa.states.size :=
      hw.succs_lt c ha nx (by simp [hs, Leangrep.RegexAutomata.Nfa.Thompson.State.succs])
    obtain ⟨h1, h2⟩ := ih hnx
    exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact h1 x hx, h2⟩

theorem contains_false_of_not_mem {s : SparseSet} {cap : Nat} (hw : s.Wf cap) {x : StateID}
    (h : x ∉ SparseSet.members s) : s.contains x = false := by
  cases hc : s.contains x
  · rfl
  · exact absurd ((SparseSet.contains_iff hw x).mp hc) h

theorem cap_fold (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (stack : Stack) (hstack : stack.items = #[]) {a : StateID} {C : List StateID} {f : StateID}
    (h : CapPath nfa a C f) : a.asUsize < nfa.states.size →
    ∀ s : SparseSet, s.Wf nfa.states.size → C.Nodup → (∀ x ∈ C, x ∉ SparseSet.members s) →
      (epsilonClosure nfa a L stack s).2 =
        (epsilonClosure nfa f L stack (C.foldl (fun s x => (s.insert x).1) s)).2 := by
  induction h with
  | stop f hf => intro _ s _ _ _; rfl
  | cap c nx C f hc t ih =>
    intro ha s hw hnd hdis
    obtain ⟨p, g, sl, hs⟩ := hc
    have hnxlt : nx.asUsize < nfa.states.size :=
      hwf.succs_lt c ha nx (by simp [hs, Leangrep.RegexAutomata.Nfa.Thompson.State.succs])
    have hcn : c ∉ SparseSet.members s := hdis c (List.mem_cons_self ..)
    rw [ecCap_gen nfa L c nx p g sl hs stack hstack s hcn hw]
    obtain ⟨hw', hm'⟩ := SparseSet.add_wf hw hsz ha hcn
    have hcC : c ∉ C := (List.nodup_cons.mp hnd).1
    simp only [List.foldl_cons, insert_new _ _ (contains_false_of_not_mem hw hcn)]
    exact ih hnxlt (s.add c) hw' (List.nodup_cons.mp hnd).2 (fun x hx => by
      rw [hm']
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hdis x (List.mem_cons_of_mem _ hx) hm
      · have : x = c := by simpa using hm
        subst this; exact hcC hx)

theorem filter_nec_self {c : StateID} {l : List StateID} (h : c ∉ l) : l.filter (nec c) = l := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact (nec_iff c x).mpr (fun e => h (e ▸ hx))

theorem filter_cap_nec (nfa : NFA) (c : StateID) (hc : nfa.isCaptureState c = true) (l : List StateID) :
    l.filter (fun q => nfa.isCaptureState q = false) =
      (l.filter (nec c)).filter (fun q => nfa.isCaptureState q = false) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : nfa.isCaptureState x = false
  · have : nec c x = true := (nec_iff c x).mpr (by rintro rfl; rw [hc] at h; cases h)
    simp [this, h]
  · simp [h]

theorem cap_strip (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (stack : Stack) (hstack : stack.items = #[]) {a : StateID} {C : List StateID} {f : StateID}
    (h : CapPath nfa a C f) : a.asUsize < nfa.states.size →
    ∀ s : SparseSet, s.Wf nfa.states.size → C.Nodup → (∀ x ∈ C, x ∉ SparseSet.members s) →
      (SparseSet.members (epsilonClosure nfa f L stack (C.foldl (fun s x => (s.insert x).1) s)).2).filter
          (fun q => nfa.isCaptureState q = false) =
        (SparseSet.members (epsilonClosure nfa f L stack s).2).filter (fun q => nfa.isCaptureState q = false) := by
  induction h with
  | stop f hf => intro _ s _ _ _; rfl
  | cap c nx C f hc t ih =>
    intro ha s hw hnd hdis
    have hc' := hc
    obtain ⟨p, g, sl, hs⟩ := hc
    have hnxlt : nx.asUsize < nfa.states.size :=
      hwf.succs_lt c ha nx (by simp [hs, Leangrep.RegexAutomata.Nfa.Thompson.State.succs])
    have hcn : c ∉ SparseSet.members s := hdis c (List.mem_cons_self ..)
    have hcC : c ∉ C := (List.nodup_cons.mp hnd).1
    have hnd' : C.Nodup := (List.nodup_cons.mp hnd).2
    have hdisC : ∀ x ∈ C, x ∉ SparseSet.members s := fun x hx => hdis x (List.mem_cons_of_mem _ hx)
    obtain ⟨hw', hm'⟩ := SparseSet.add_wf hw hsz ha hcn
    obtain ⟨hltC, hflt⟩ := CapPath.lt hwf t hnxlt
    have hI0 := insertFold_members nfa.states.size hsz C s hw hnd' hltC hdisC
    have hI1 := insertFold_members nfa.states.size hsz C (s.add c) hw' hnd' hltC (fun x hx => by
      rw [hm']
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hdisC x hx hm
      · have : x = c := by simpa using hm
        subst this; exact hcC hx)
    simp only [List.foldl_cons, insert_new _ _ (contains_false_of_not_mem hw hcn)]
    rw [filter_cap_nec nfa c (capture_isCapture nfa c nx ⟨p, g, sl, hs⟩),
      ec_skew nfa L hwf hsz c nx ⟨p, g, sl, hs⟩ stack hstack
        (C.foldl (fun s x => (s.insert x).1) s) (C.foldl (fun s x => (s.insert x).1) (s.add c)) hI0.1 hI1.1 ?_ ?_ f
        hflt ?_,
      ← filter_cap_nec nfa c (capture_isCapture nfa c nx ⟨p, g, sl, hs⟩)]
    · exact ih hnxlt s hw hnd' hdisC
    · rw [hI0.2, hI1.2, hm']
      have hcs : c ∉ SparseSet.members s ++ C := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hcn hm
        · exact hcC hm
      have hself : (c == c) = true := StateID.beq_iff.mpr rfl
      rw [List.append_assoc, List.filter_append, List.filter_append, filter_nec_self hcn,
        filter_nec_self hcC]
      have hs1 : List.filter (nec c) [c] = [] := by simp [nec, hself]
      rw [hs1, filter_nec_self (fun hm => hcs hm)]
      simp
    · rw [hI1.2, hm']; simp
    · cases t with
      | stop _ hf =>
        right; right
        refine ⟨rfl, ?_⟩
        intro e
        have := capture_isCapture nfa c nx ⟨p, g, sl, hs⟩
        rw [← e, hf] at this; cases this
      | cap c2 nx2 C2 _ hc2 t2 =>
        right; left
        rw [hI0.2]
        exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The key step of `recomp_start_eq`: the closure from a state `root` that starts a chain of capture states
(`startAnchored = startUnanchored` allows it) has, without its capture states, the members of the closure from the end
`f0` of the chain, in the same order, though the second run starts with an empty set. -/
theorem ec_skip_captures (nfa : NFA) (L : LookSet) (root f0 : StateID) (C : List StateID) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hp : CapPath nfa root C f0) :
    (SparseSet.members (epsilonClosure nfa root L {} (SparseSet.new nfa.states.size)).2).filter
        (fun q => nfa.isCaptureState q = false) =
      (SparseSet.members (epsilonClosure nfa f0 L {} (SparseSet.new nfa.states.size)).2).filter
        (fun q => nfa.isCaptureState q = false) := by
  have hlt : root.asUsize < nfa.states.size ∨ (C = [] ∧ root = f0) := by
    cases hp with
    | stop _ _ => exact Or.inr ⟨rfl, rfl⟩
    | cap c nx C f hc t =>
      obtain ⟨p, g, sl, hs⟩ := hc
      exact Or.inl (cap_lt nfa _ nx p g sl hs)
  rcases hlt with hlt | ⟨rfl, rfl⟩
  · have hnew := SparseSet.resize_wf ({ len := 0, dense := #[], sparse := #[] } : SparseSet) nfa.states.size hsz
    have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := hnew.1
    have hNm : SparseSet.members (SparseSet.new nfa.states.size) = [] := hnew.2
    rw [cap_fold nfa L hwf hsz {} rfl hp hlt _ hN hp.nodup (fun x _ => by rw [hNm]; nofun)]
    exact cap_strip nfa L hwf hsz {} rfl hp hlt _ hN hp.nodup (fun x _ => by rw [hNm]; nofun)
  · rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.ec_skip_captures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ec_skip_captures

end Leangrep.RegexAutomata.Hybrid


/-! ## P20.17k2b1b: the filtered `recomp_start_eq` (session 390)

The route: `ec_head` (the first member a closure adds is its start state, behind the old members: `ecIn_ext`,
`ecInner_ext`), `startNew'` (`startNew` with the order of the closure exposed), `start_recomp` (the filtered
thread list of one start state is the filtered closure from `startUnanchored` under look-arounds that are right on
the states `StartE` reaches), then `epsilonClosure_agree` for the two states. -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-- One turn of `ecIn` from a related state to itself: the set is unchanged when it holds the state in hand, else
that state is added at the end. -/
theorem ecIn_ext (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (s : Stack × SparseSet × StateID) (h : CongRel nfa.states.size s s) :
    ∃ r, (ecIn nfa L s = .done r ∨ ecIn nfa L s = .yield r) ∧ CongRel nfa.states.size r r ∧
      (s.2.1.contains s.2.2 = true → r.2.1 = s.2.1) ∧
      (s.2.1.contains s.2.2 = false → r.2.1 = s.2.1.add s.2.2) := by
  obtain ⟨stk, set, id⟩ := s
  obtain ⟨hit, hlt, hw, hw', hm, hide, hidlt⟩ := h
  dsimp only at hit hlt hw hw' hm hide hidlt
  by_cases hc : set.contains id = true
  · have e : ecIn nfa L (stk, set, id) = .done (stk, set, id) := by
      simp only [ecIn, insert_old _ _ hc]; simp
    exact ⟨(stk, set, id), Or.inl e, ⟨hit, hlt, hw, hw', hm, rfl, hidlt⟩, fun _ => rfl,
      fun h => by rw [hc] at h; cases h⟩
  · have hc' : set.contains id = false := by simpa using hc
    have hnm : id ∉ SparseSet.members set := fun h => hc ((SparseSet.contains_iff hw id).mpr h)
    obtain ⟨hwa, hma⟩ := SparseSet.add_wf hw hsz hidlt hnm
    rw [ecIn_new _ _ _ _ _ hc']
    rcases ecNew_congr nfa L hwf stk stk (set.add id) (set.add id) id hidlt rfl hlt with
      ⟨h1, _⟩ | ⟨stk2, stk2', nx, h1, _, hit2, hlt2, hnx⟩
    · refine ⟨_, Or.inl h1, ⟨rfl, hlt, hwa, hwa, rfl, rfl, hidlt⟩, ?_, fun _ => rfl⟩
      intro h; rw [hc'] at h; cases h
    · refine ⟨_, Or.inr h1, ⟨rfl, hlt2, hwa, hwa, rfl, rfl, hnx⟩, ?_, fun _ => rfl⟩
      intro h; rw [hc'] at h; cases h

/-- The inner loop only appends to the set. -/
theorem ecInner_ext (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (st0 : Stack × SparseSet × StateID) (h0 : CongRel nfa.states.size st0 st0) :
    CongRel nfa.states.size (ecInner nfa L st0) (ecInner nfa L st0) ∧
      ∃ T, SparseSet.members (ecInner nfa L st0).2.1 = SparseSet.members st0.2.1 ++ T := by
  have := loop_inv (fun s' s : Stack × SparseSet × StateID => nfa.states.size - s'.2.1.len < nfa.states.size - s.2.1.len)
    (InvImage.wf (fun s : Stack × SparseSet × StateID => nfa.states.size - s.2.1.len) Nat.lt_wfRel.wf)
    (fun s => CongRel nfa.states.size s s ∧ ∃ T, SparseSet.members s.2.1 = SparseSet.members st0.2.1 ++ T)
    (fun s => CongRel nfa.states.size s s ∧ ∃ T, SparseSet.members s.2.1 = SparseSet.members st0.2.1 ++ T)
    (fun _ s => ecIn nfa L s) ?_ st0 ⟨h0, [], by simp⟩
  · exact this
  rintro s ⟨hc, T, hT⟩
  obtain ⟨r, hr, hcr, h1, h2⟩ := ecIn_ext nfa L hwf hsz s hc
  have hX : ∃ T', SparseSet.members r.2.1 = SparseSet.members s.2.1 ++ T' := by
    cases hcs : s.2.1.contains s.2.2
    · have hnm : s.2.2 ∉ SparseSet.members s.2.1 := fun h => by
        have := (SparseSet.contains_iff hc.wf _).mpr h; rw [hcs] at this; cases this
      exact ⟨[s.2.2], by rw [h2 hcs]; exact (SparseSet.add_wf hc.wf hsz hc.id_lt hnm).2⟩
    · exact ⟨[], by rw [h1 hcs]; simp⟩
  obtain ⟨T', hT'⟩ := hX
  have hQ : CongRel nfa.states.size r r ∧ ∃ T, SparseSet.members r.2.1 = SparseSet.members st0.2.1 ++ T :=
    ⟨hcr, T ++ T', by rw [hT', hT, List.append_assoc]⟩
  rcases hr with hr | hr
  · simp only [hr]; exact hQ
  · simp only [hr]
    refine ⟨hQ, ?_⟩
    rcases ecIn_congr nfa L hwf hsz s s hc with ⟨a, b, h1, _, _, _⟩ | ⟨a, b, h1, h2, hab, hlen⟩
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
      have := hab.wf.2.2.1
      have := hc.wf.2.2.1
      omega


/-- A closure from `f`, which is not in the set, adds `f` first, behind the old members (`epsilonClosure_spec` gives
membership only). -/
theorem ec_head (nfa : NFA) (L : LookSet) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (stack : Stack) (hstack : stack.items = #[]) (s : SparseSet) (hs : s.Wf nfa.states.size) (f : StateID)
    (hf : f.asUsize < nfa.states.size) (hfn : f ∉ SparseSet.members s) :
    ∃ R, SparseSet.members (epsilonClosure nfa f L stack s).2 = SparseSet.members s ++ f :: R := by
  have hc0 := contains_false_of_not_mem hs hfn
  obtain ⟨hwa, hma⟩ := SparseSet.add_wf hs hsz hf hfn
  rw [epsilonClosure_eq]
  by_cases he : (!(nfa.state f).isEpsilon) = true
  · simp only [he, ite_true]
    rw [insert_new _ _ hc0]
    exact ⟨[], by simp only []; rw [hma]⟩
  · simp only [he]
    have hit : ((stack.push f).pop).items = #[] := by simp [Stack.push_items, Stack.pop_items, hstack]
    have hc : CongRel nfa.states.size ((stack.push f).pop, s, f) ((stack.push f).pop, s, f) :=
      ⟨rfl, fun x hx => (by rw [hit] at hx; exact absurd hx (by simp)), hs, hs, rfl, rfl, hf⟩
    obtain ⟨r, hr, hcr, -, h2⟩ := ecIn_ext nfa L hwf hsz _ hc
    have hX : CongRel nfa.states.size (ecInner nfa L ((stack.push f).pop, s, f))
          (ecInner nfa L ((stack.push f).pop, s, f)) ∧
        ∃ T, SparseSet.members (ecInner nfa L ((stack.push f).pop, s, f)).2.1 = SparseSet.members s ++ f :: T := by
      have hr2 : r.2.1 = s.add f := h2 hc0
      rcases hr with hr | hr
      · rw [ecInner_done _ _ _ _ hr]
        exact ⟨hcr, [], by rw [hr2, hma]⟩
      · rw [ecInner_yield _ _ _ _ hr]
        obtain ⟨h1, T, hT⟩ := ecInner_ext nfa L hwf hsz r hcr
        exact ⟨h1, T, by rw [hT, hr2, hma]; simp⟩
    rw [loop_step, ecOut_push]
    obtain ⟨hX1, T0, hT0⟩ := hX
    generalize ecInner nfa L ((stack.push f).pop, s, f) = X at hX1 hT0 ⊢
    simp only []
    have := loop_inv (fun s' s : Stack × SparseSet => Prod.Lex (· < ·) (· < ·) (nfa.states.size - s'.2.len, s'.1.items.size)
        (nfa.states.size - s.2.len, s.1.items.size))
      (InvImage.wf (fun s : Stack × SparseSet => (nfa.states.size - s.2.len, s.1.items.size))
        (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      (fun b => CongRelO nfa.states.size b b ∧ ∃ T, SparseSet.members b.2 = SparseSet.members s ++ f :: T)
      (fun b => ∃ T, SparseSet.members b.2 = SparseSet.members s ++ f :: T)
      (fun _ b => ecOut nfa L b) ?_ (X.1, X.2.1)
      ⟨⟨hX1.items, hX1.lt_items, hX1.wf, hX1.wf, rfl⟩, T0, hT0⟩
    · obtain ⟨T, hT⟩ := this
      exact ⟨T, hT⟩
    rintro ⟨stk, set⟩ ⟨hc, T, hT⟩
    obtain ⟨hit', hlt, hw, -, -⟩ := hc
    dsimp only at hit' hlt hw hT
    by_cases hh : stk.items.size > 0
    · have e1 : ecOut nfa L (stk, set) = .yield ((ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).1,
          (ecInner nfa L (stk.pop, set, stk.items[stk.items.size - 1])).2.1) := by simp [ecOut, hh]
      have hc0 : CongRel nfa.states.size (stk.pop, set, stk.items[stk.items.size - 1])
          (stk.pop, set, stk.items[stk.items.size - 1]) :=
        ⟨rfl, fun x hx => hlt x (mem_of_mem_pop' _ x hx), hw, hw, rfl, rfl, hlt _ (Array.getElem_mem _)⟩
      obtain ⟨hr, T1, hT1⟩ := ecInner_ext nfa L hwf hsz _ hc0
      simp only [e1]
      refine ⟨⟨⟨hr.items, hr.lt_items, hr.wf, hr.wf, rfl⟩, T ++ T1, ?_⟩, ?_⟩
      · dsimp only at hT1 ⊢
        rw [hT1, hT, List.append_assoc]
        simp
      · rcases ecOut_congr nfa L hwf hsz (stk, set) (stk, set) ⟨hit', hlt, hw, hw, rfl⟩ with
          ⟨a, b, h1, h2, hab⟩ | ⟨a, b, h1, h2, hab, hlex⟩
        · rw [e1] at h1; cases h1
        · rw [e1] at h1; cases h1; exact hlex
    · have e1 : ecOut nfa L (stk, set) = .done (stk, set) := by simp [ecOut, hh]
      simp only [e1]
      exact ⟨T, hT⟩

theorem CapPath.caps {nfa : NFA} {a : StateID} {C : List StateID} {f : StateID} (h : CapPath nfa a C f) :
    ∀ x ∈ C, nfa.isCaptureState x = true := by
  induction h with
  | stop f hf => intro x hx; cases hx
  | cap c nx C f hc t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact capture_isCapture nfa _ nx hc
    · exact ih x hx

/-- A chain of `EpsStepL` steps to a state that is not a capture state passes through a chain of capture states
(`CapPath`) to a state `f` that reaches it. -/
theorem capChain (nfa : NFA) (LH : LookSet) {a c : StateID} (h : nfa.EpsReachL LH (fun _ => False) a c)
    (hc : nfa.isCaptureState c = false) :
    ∃ C f, CapPath nfa a C f ∧ nfa.EpsReachL LH (fun _ => False) f c := by
  induction h with
  | refl a ha => exact ⟨[], a, CapPath.stop a hc, .refl a ha⟩
  | step a b c ha hab t ih =>
    cases hst : nfa.state a with
    | capture nx p g sl =>
      have hb : b = nx := by simpa [NFA.EpsStepL, hst] using hab
      subst hb
      obtain ⟨C, f, hp, hr⟩ := ih hc
      exact ⟨a :: C, f, CapPath.cap a b C f ⟨p, g, sl, hst⟩ hp, hr⟩
    | _ =>
      have : nfa.isCaptureState a = false := by simp [NFA.isCaptureState, hst]
      exact ⟨[], a, CapPath.stop a this, .step a b c ha hab t⟩

theorem startNew' (nfa : NFA) (st : Start) (stack : Stack) (set : SparseSet) (B : StateBuilderMatches)
    (S : State) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hset : set.Wf nfa.states.size) (hstack : stack.items = #[])
    (hB : B = setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches)
    (hS : S = (startBuilder nfa nfa.startUnanchored st stack set).1.toState) :
    ∃ new : List StateID,
      new = SparseSet.members (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2 ∧
      (∀ r, r ∈ new ↔ nfa.EpsReachL B.lookHave (fun _ => False) nfa.startUnanchored r) ∧
      (∀ x ∈ new, ∀ y, nfa.EpsStepL B.lookHave x y → y ∈ new) ∧
      S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false) ∧
      (S.decode.ids = [] → S.lookNeed.isEmpty = true) ∧
      (S.lookNeed.isEmpty = false → S.lookHave = B.lookHave) := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  obtain ⟨hw, hsize, hcl, hprev, hrepr, hneed, hm⟩ := sls_basic nfa st
  rw [← hB] at hw hsize hcl hprev hrepr hneed hm
  have hcw := Leangrep.RegexAutomata.Util.SparseSet.clear_wf hset
  obtain ⟨hcw', hstk, new, hnew⟩ := epsilonClosure_spec nfa B.lookHave stack set.clear nfa.startUnanchored hwf hsz
    hcw.1 hstack hsl
  rw [hcw.2] at hnew
  have hA := addNfaStates_spec nfa (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2 B.intoNfa hsz hcw'
    hcl hprev hneed
  have hSe : S = (addNfaStates nfa (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2
      B.intoNfa).toState := by
    rw [hS, startBuilder_eq, hB]
  obtain ⟨hmem, hreach, hclosed⟩ := hnew
  have hmem' : SparseSet.members (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2 = new := by
    rw [hmem]; rfl
  have hids : S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false) := by
    rw [hSe, hA.2.1, hmem']
  refine ⟨new, hmem'.symm, fun r => ?_, ?_, hids, ?_, ?_⟩
  · rw [hreach r]
    constructor
    · exact epsReachL_avoid (fun x hx => by cases hx)
    · exact epsReachL_avoid (fun x hx => by cases hx)
  · intro x hx y hxy
    rw [← hmem']; exact hclosed x hx y hxy
  · intro h0
    have hnl : ∀ x ∈ SparseSet.members (epsilonClosure nfa nfa.startUnanchored B.lookHave stack set.clear).2,
        ∀ k n, nfa.state x ≠ .look k n := by
      intro x hx k n hst
      rw [hmem'] at hx
      have : x ∈ S.decode.ids := by
        rw [hids]
        exact List.mem_filter.mpr ⟨hx, by simp [NFA.isCaptureState, hst]⟩
      rw [h0] at this
      cases this
    have h9 : 9 ≤ B.intoNfa.repr.size := by rw [hrepr, hsize]; exact Nat.le_refl 9
    have := addNfaStates_lookNeed_nolook nfa _ B.intoNfa hcw' h9 hneed hnl
    rw [hSe]
    show (addNfaStates nfa _ B.intoNfa).lookNeed.isEmpty = true
    rw [this]; rfl
  · intro h
    rw [hSe] at h ⊢
    rw [hA.2.2.2.2.2.2]
    simp only [h]
    show ReprSlice.lookHave B.intoNfa.repr = ReprSlice.lookHave B.bytes
    rw [hrepr]

/-- The states the start closure reaches by true epsilon steps at `k`. -/
def StartE (nfa : NFA) (input : Input) (k : Nat) (x : StateID) : Prop :=
  nfa.EpsReach input.haystack input.haystackStart k (fun _ => False) nfa.startUnanchored x

/-- A look set whose looks are the true ones at `k` on every look state of `StartE`. -/
def StartAgree (nfa : NFA) (input : Input) (k : Nat) (L : LookSet) : Prop :=
  ∀ x l n, StartE nfa input k x → nfa.state x = .look l n →
    (L.contains l = true ↔ nfa.lookMatcher.matches l input.haystack k input.haystackStart = true)

theorem epsStepL_at (nfa : NFA) (hay : ByteArray) (hs pos : Nat) (L : LookSet) (a b : StateID)
    (hlk : ∀ l n, nfa.state a = .look l n →
      (L.contains l = true ↔ nfa.lookMatcher.matches l hay pos hs = true)) :
    nfa.EpsStepL L a b ↔ nfa.EpsStep hay hs pos a b := by
  rw [NFA.epsStep_iff]
  unfold NFA.EpsStepL
  cases hst : nfa.state a with
  | look l next => simp only [hlk l next hst]
  | _ => rfl

theorem start_case1 (nfa : NFA) (input : Input) (k : Nat) (S : State) (new : List StateID) (LH : LookSet)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hOk : S.Ok nfa)
    (hlook : LookOk nfa input k S)
    (hnew : ∀ r, r ∈ new ↔ nfa.EpsReachL LH (fun _ => False) nfa.startUnanchored r)
    (hcl : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y → y ∈ new)
    (hids : S.decode.ids = new.filter (fun q => nfa.isCaptureState q = false))
    (hLH : S.lookNeed.isEmpty = false → S.lookHave = LH)
    (hng' : S.lookNeed.isEmpty = true ∨
      ((lookAfter nfa S (unitAt input.haystack k)).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true) :
    StartAgree nfa input k LH := by
  obtain ⟨hidlt, hneed⟩ := Ok_facts nfa S hOk hsz
  have hagpt : ∀ x ∈ new, ∀ l n, nfa.state x = .look l n →
      (LH.contains l = true ↔ nfa.lookMatcher.matches l input.haystack k input.haystackStart = true) := by
    intro x hx l n hst
    have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
    have hxids : x ∈ S.decode.ids := by
      rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
    have hN : S.lookNeed.contains l = true := (hneed l).mpr ⟨x, hxids, n, hst⟩
    have hne : S.lookNeed.isEmpty = false := isEmpty_false_of_contains _ l hN
    have hng : ((lookAfter nfa S (unitAt input.haystack k)).subtract S.lookHave
        |>.intersect S.lookNeed).isEmpty = true := by
      rcases hng' with h' | h'
      · rw [hne] at h'; exact absurd h' (by simp)
      · exact h'
    have := epsStep_agree nfa input k S x n hOk hsz hsum hlook hxids hng
    rw [hLH hne] at this
    rw [NFA.epsStep_iff] at this
    unfold NFA.EpsStepL at this
    simp only [hst] at this
    simpa using this
  have hag : ∀ x ∈ new, ∀ y, nfa.EpsStepL LH x y ↔
      nfa.EpsStep input.haystack input.haystackStart k x y :=
    fun x hx y => epsStepL_at nfa _ _ _ LH x y (fun l n hst => hagpt x hx l n hst)
  have hreach : ∀ a c, nfa.EpsReach input.haystack input.haystackStart k (fun _ => False) a c →
      a ∈ new → c ∈ new := by
    intro a c h
    induction h with
    | refl a ha => exact id
    | step a b c ha hab t ih => exact fun han => ih (hcl a han b ((hag a han b).mpr hab))
  intro x l n hx hst
  exact hagpt x (hreach _ _ hx ((hnew _).mpr (.refl _ (fun h => h)))) l n hst

theorem CapPath.end_nc {nfa : NFA} {a : StateID} {C : List StateID} {f : StateID} (h : CapPath nfa a C f) :
    nfa.isCaptureState f = false := by
  induction h with
  | stop f hf => exact hf
  | cap c nx C f hc t ih => exact ih

/-- The filtered thread list of a start state is the filtered closure from `startUnanchored` under look-arounds
`L` that are right on the states of `StartE`. -/
theorem start_recomp (nfa : NFA) (input : Input) (k : Nat) (st : Start) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary)
    (h : LookOk nfa input k (startState0 nfa nfa.startUnanchored st)) :
    ∃ L : LookSet, StartAgree nfa input k L ∧
      (recomp nfa (startState0 nfa nfa.startUnanchored st) (unitAt input.haystack k)).filter
          (fun q => nfa.isCaptureState q = false) =
        (SparseSet.members
          (epsilonClosure nfa nfa.startUnanchored L {} (SparseSet.new nfa.states.size)).2).filter
          (fun q => nfa.isCaptureState q = false) := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  obtain ⟨hnw, hnm⟩ := sparseSet_new_wf nfa.states.size hsz
  obtain ⟨S, hS⟩ : ∃ S, S = startState0 nfa nfa.startUnanchored st := ⟨_, rfl⟩
  rw [← hS] at h ⊢
  have hSb : S = (startBuilder nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size)).1.toState := hS
  have hOk : S.Ok nfa := by
    rw [hSb]
    exact (startBuilder_spec nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hsl).2.2.1
  obtain ⟨new, hnewdef, hnew, hcl, hids, hids0, hLH⟩ :=
    startNew' nfa st {} (SparseSet.new nfa.states.size) _ S hwf hsz hnw rfl rfl hSb
  generalize (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches).lookHave = LH at hnewdef hnew hcl hLH
  obtain ⟨hnw', hnm'⟩ := Leangrep.RegexAutomata.Util.SparseSet.clear_wf hnw
  have hM : new = SparseSet.members (epsilonClosure nfa nfa.startUnanchored LH {} (SparseSet.new nfa.states.size)).2 := by
    rw [hnewdef]
    exact epsilonClosure_congr nfa LH {} {} (SparseSet.new nfa.states.size).clear (SparseSet.new nfa.states.size)
      nfa.startUnanchored hwf hsz hnw' hnw (by rw [hnm', hnm]) rfl rfl hsl
  obtain ⟨hidlt, hneed⟩ := Ok_facts nfa S hOk hsz
  obtain ⟨hnd, hlt, hsub, hcase⟩ := recomp_blocks nfa S (unitAt input.haystack k) hwf hsz hOk
  rcases hcase with ⟨he, hng'⟩ | ⟨hne1, hng2, hblk⟩
  · refine ⟨LH, start_case1 nfa input k S new LH hsz hsum hOk h hnew hcl hids hLH hng', ?_⟩
    rw [he, hids, hM]
    simp [List.filter_filter]
  · obtain ⟨hnd2, hlt2, hfold⟩ := recomp_eq_fold nfa S (unitAt input.haystack k) hsz hOk
    have hrec := hfold hne1 hng2
    refine ⟨lookAfter nfa S (unitAt input.haystack k), fun x l n _ hst => h hne1 l (hsum x l n hst), ?_⟩
    have hidsne : S.decode.ids ≠ [] := fun h0 => by
      have := hids0 h0; rw [hne1] at this; cases this
    obtain ⟨f0, tl, hcons⟩ : ∃ f0 tl, S.decode.ids = f0 :: tl := by
      cases hh : S.decode.ids with
      | nil => exact absurd hh hidsne
      | cons a b => exact ⟨a, b, rfl⟩
    have hf0 : f0 ∈ S.decode.ids := by rw [hcons]; simp
    have hf0new : f0 ∈ new := by rw [hids] at hf0; exact (List.mem_filter.mp hf0).1
    have hf0nc : nfa.isCaptureState f0 = false := by
      rw [hids] at hf0; simpa using (List.mem_filter.mp hf0).2
    obtain ⟨C, f', hcp, -⟩ := capChain nfa LH ((hnew f0).mp hf0new) hf0nc
    obtain ⟨hltC, hf'lt⟩ := CapPath.lt hwf hcp hsl
    have hI := insertFold_members nfa.states.size hsz C (SparseSet.new nfa.states.size) hnw hcp.nodup hltC
      (fun x _ => by rw [hnm]; nofun)
    have hfn : f' ∉ SparseSet.members (C.foldl (fun s x => (s.insert x).1) (SparseSet.new nfa.states.size)) := by
      rw [hI.2, hnm, List.nil_append]
      intro hm
      have := hcp.caps f' hm
      rw [hcp.end_nc] at this; cases this
    obtain ⟨R, hR⟩ := ec_head nfa LH hwf hsz {} rfl _ hI.1 f' hf'lt hfn
    have hMeq : new = C ++ f' :: R := by
      rw [hM, cap_fold nfa LH hwf hsz {} rfl hcp hsl _ hnw hcp.nodup (fun x _ => by rw [hnm]; nofun), hR, hI.2, hnm,
        List.nil_append]
    have hidsEq : S.decode.ids = f' :: R.filter (fun q => nfa.isCaptureState q = false) := by
      have hC : C.filter (fun q => nfa.isCaptureState q = false) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by have := hcp.caps x hx; simp [this])
      rw [hids, hMeq, List.filter_append, hC, List.nil_append, List.filter_cons]
      simp [hcp.end_nc]
    have hff : f' = f0 := by rw [hidsEq] at hcons; exact (List.cons.inj hcons).1
    subst hff
    have hmono : ∀ l, LH.contains l = true → (lookAfter nfa S (unitAt input.haystack k)).contains l = true :=
      fun l hl => lookAfter_mono nfa S _ l (by rw [hLH hne1]; exact hl)
    obtain ⟨hw1, hs1, new1, hn1, hiff1, -⟩ :=
      epsilonClosure_spec nfa (lookAfter nfa S (unitAt input.haystack k)) {} (SparseSet.new nfa.states.size) f'
        hwf hsz hnw rfl hf'lt
    have hmemtl : ∀ x ∈ tl, x ∈ SparseSet.members (epsilonClosure nfa f' (lookAfter nfa S (unitAt input.haystack k)) {}
        (SparseSet.new nfa.states.size)).2 ∧ x.asUsize < nfa.states.size := by
      intro x hx
      have hxids : x ∈ S.decode.ids := by rw [hcons]; exact List.mem_cons_of_mem _ hx
      refine ⟨?_, hidlt x hxids⟩
      have hxnew : x ∈ new := by rw [hids] at hxids; exact (List.mem_filter.mp hxids).1
      have hxnc : nfa.isCaptureState x = false := by
        rw [hids] at hxids; simpa using (List.mem_filter.mp hxids).2
      obtain ⟨C', f'', hcp', hr''⟩ := capChain nfa LH ((hnew x).mp hxnew) hxnc
      obtain ⟨-, e2⟩ := hcp.det hcp'
      subst e2
      have := epsReachL_avoid (S' := fun z => z ∈ SparseSet.members (SparseSet.new nfa.states.size))
        (fun z hz => by rw [hnm] at hz; cases hz) (epsReachL_mono' hmono hr'')
      rw [hn1, hnm, List.nil_append]
      exact (hiff1 x).mpr this
    have key : SparseSet.members (tl.foldl (fun (p : Stack × SparseSet) id =>
          epsilonClosure nfa id (lookAfter nfa S (unitAt input.haystack k)) p.1 p.2)
        (epsilonClosure nfa f' (lookAfter nfa S (unitAt input.haystack k)) {} (SparseSet.new nfa.states.size))).2 =
        SparseSet.members (epsilonClosure nfa f' (lookAfter nfa S (unitAt input.haystack k)) {}
          (SparseSet.new nfa.states.size)).2 :=
      closureFold_noop nfa (lookAfter nfa S (unitAt input.haystack k)) hwf hsz tl _ _ hw1 hs1 hmemtl
    rw [hrec, hcons]
    simp only [List.foldl_cons]
    rw [key]
    exact (ec_skip_captures nfa (lookAfter nfa S (unitAt input.haystack k)) nfa.startUnanchored f' C hwf hsz hcp).symm

/-- Two start states that are `LookOk` at `k` have the same thread-eligible states in the same order: `recomp`'s lists
are equal after the filter of `Rep.ids` (unfiltered they differ: `(?Rm:^)(a)` on `\na`, `k = 1`, the starts `lineCR`
and `lineLF`: `.lake/p20/P20.17k2/Cex.lean`). -/
theorem recomp_start_eq (nfa : NFA) (input : Input) (k : Nat) (st1 st2 : Start) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hv : input.ValidH) (hk : k ≤ input.haystack.size)
    (h1 : LookOk nfa input k (startState0 nfa nfa.startUnanchored st1))
    (h2 : LookOk nfa input k (startState0 nfa nfa.startUnanchored st2)) :
    (recomp nfa (startState0 nfa nfa.startUnanchored st1) (unitAt input.haystack k)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) =
      (recomp nfa (startState0 nfa nfa.startUnanchored st2) (unitAt input.haystack k)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
  obtain ⟨L1, ha1, e1⟩ := start_recomp nfa input k st1 hwf hsz hsum h1
  obtain ⟨L2, ha2, e2⟩ := start_recomp nfa input k st2 hwf hsz hsum h2
  have hsl := hwf.unanchored_lt
  obtain ⟨hnw, -⟩ := sparseSet_new_wf nfa.states.size hsz
  have hag := epsilonClosure_agree nfa L1 L2 {} (SparseSet.new nfa.states.size) nfa.startUnanchored hwf hsz hnw rfl
    hsl (StartE nfa input k) (NFA.EpsReach.refl _ (fun h => h))
    (fun x y hx hxy => NFA.EpsReach.snoc hx
      ((epsStepL_at nfa input.haystack input.haystackStart k L1 x y (fun l n hst => ha1 x l n hx hst)).mp hxy)
      (fun h => h))
    (fun x l n hx hst => Bool.eq_iff_iff.mpr ((ha1 x l n hx hst).trans (ha2 x l n hx hst).symm))
  have hmem := congrArg (fun p : Stack × SparseSet => SparseSet.members p.2) hag
  have hfin : ∀ l : List StateID, l.filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) =
      (l.filter (fun q => nfa.isCaptureState q = false)).filter
        (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) := by
    intro l
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : nfa.isCaptureState x = false
    · simp [hx]
    · have : nfa.isCaptureState x = true := by simpa using hx
      simp [this]
  rw [hfin (recomp nfa (startState0 nfa nfa.startUnanchored st1) (unitAt input.haystack k)),
    hfin (recomp nfa (startState0 nfa nfa.startUnanchored st2) (unitAt input.haystack k)), e1, e2]
  rw [hmem]

/-- info: 'Leangrep.RegexAutomata.Hybrid.recomp_start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recomp_start_eq

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17k2b2 (session 391): `jump_rep`: the state the loop continues with after the prefilter's jump -/

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexSyntax.Hir (LookSet)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

/-- `prefix_last` of `startRep`, for the start state alone and any unit (`startRep`'s last block). -/
theorem start_prefix_last (nfa : NFA) (st : Start) (u : Util.Alphabet.Unit) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored) :
    (recomp nfa (startState0 nfa nfa.startUnanchored st) u).getLast? = some nfa.prefixState := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  obtain ⟨S, hS⟩ : ∃ S, S = startState0 nfa nfa.startUnanchored st := ⟨_, rfl⟩
  rw [← hS]
  have hOk : S.Ok nfa := by
    rw [hS]; exact (startBuilder_spec nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hsl).2.2.1
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st {} (SparseSet.new nfa.states.size)
    (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches) S hwf hsz hpre hnw rfl rfl hS
  have hsid_new : nfa.startUnanchored ∈ new := (hnew _).mpr (.refl _ (fun h => h))
  obtain ⟨X0, hX0, -⟩ := hpfx hne
  obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
  have hcs : nfa.isCaptureState nfa.startUnanchored = false := by simp [NFA.isCaptureState, hsu]
  have hcp : nfa.isCaptureState nfa.prefixState = false := by simp [NFA.isCaptureState, hpst]
  have hnl : S.lookNeed.isEmpty = true → ∀ x ∈ new, ∀ l n, nfa.state x ≠ .look l n := by
    intro hlnE x hx l n hst
    have hcx : nfa.isCaptureState x = false := by simp [NFA.isCaptureState, hst]
    have hxids : x ∈ S.decode.ids := by rw [hids]; exact List.mem_filter.mpr ⟨hx, by simpa using hcx⟩
    obtain ⟨-, hneed⟩ := Ok_facts nfa S hOk hsz
    have hN := (hneed l).mpr ⟨x, hxids, n, hst⟩
    have hNe := isEmpty_false_of_contains _ l hN
    rw [hlnE] at hNe; exact absurd hNe (by simp)
  have hids' : S.decode.ids = [] ++ nfa.startUnanchored :: (X0.filter (fun q => nfa.isCaptureState q = false) ++
      [nfa.prefixState]) := by
    rw [hids, hX0]; simp [List.filter_append, hcs, hcp]
  refine recomp_last nfa S _ [] _ hwf hsz hOk hpre hne hids' (List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩) ?_
  intro x hx
  have hxn : x ∈ new := by
    rw [hX0]
    rcases List.mem_append.mp hx with h | h
    · simp [(List.mem_filter.mp h).1]
    · simp at h; subst h; simp
  have h := (hnew x).mp hxn
  cases hl : S.lookNeed.isEmpty
  · rw [hLH hl]; exact h
  · exact epsReachL_nolook new hcl (hnl hl) h hsid_new


theorem jump_rep (nfa : NFA) (input : Input) (anch : Bool) (pre : Util.Prefilter) (p0 k : Nat) (S S2 : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (span : Span) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hpl : nfa.PrefixLooks) (hrev : nfa.reverse = false) (hv : input.ValidH) (hno : input.anchored = .no)
    (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored)
    (hskip : PrefilterSkipsH pre input (nfa.StartsH input)) (hp0 : input.start ≤ p0) (hpe : p0 ≤ input.end)
    (hk : p0 ≤ k ∧ k ≤ p0 + 1) (hrep : Rep nfa input anch k S none th rs)
    (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st)
    (hf : pre.find input.haystack ⟨p0, input.end⟩ = some span) (hjump : k ≤ span.start)
    (hle : span.start ≤ input.end)
    (hS2 : (nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = S) ∨
      S2 = startState0 nfa nfa.startUnanchored
        (startOfLB nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind))
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
      (input.haystackStart < span.start → input.haystack[span.start - 1]! < 0x80)) :
    ∃ th2 rs2, Rep nfa input anch span.start S2 none th2 rs2 := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  have hrs : rs = none := by
    rcases hrep.record with ⟨-, h⟩ | ⟨r, p, e, h, -⟩
    · exact h
    · cases h
  have hskip0 : ∀ p, p0 ≤ p → p < span.start → ¬ nfa.StartsH input p := by
    have h := hskip p0 hp0 hpe
    rw [hf] at h
    exact h.2
  have hpos := hrep.pos_range
  have hfresh := ustart_fresh nfa input anch k S none th rs hwf hsz hpre hsum hrev hv hno hsa hanch hrep hS
  -- `S2` is a start state, `LookOk` at `span.start`
  obtain ⟨st', hS2'⟩ : ∃ st', S2 = startState0 nfa nfa.startUnanchored st' := by
    rcases hS2 with ⟨-, rfl⟩ | h
    · exact hS
    · exact ⟨_, h⟩
  have hlook2 : LookOk nfa input span.start S2 := by
    rcases hS2 with ⟨huni, rfl⟩ | h
    · obtain ⟨st, rfl⟩ := hS
      have := (startBuilder_universal nfa st st hwf hsz hpl huni).1
      intro hne
      rw [this] at hne
      cases hne
    · have hset : input.setStart span.start = { input with span := { input.span with start := span.start } } := by
        have hc : (input.span.end ≤ input.haystack.size && span.start ≤ input.span.end + 1) = true := by
          have := hv.end_le
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨this, by have h2 : input.end = input.span.end := rfl; omega⟩
        simp only [Input.setStart, Input.setSpan, hc, ↓reduceIte]
      rw [hset] at h
      have hv' : ({ input with span := { input.span with start := span.start } } : Input).ValidH :=
        ⟨hv.end_le, by have := hv.hs_le; show input.haystackStart ≤ span.start; omega, hv.size_lt, hv.noEnd⟩
      rw [h]
      exact start_look nfa { input with span := { input.span with start := span.start } } nfa.startUnanchored {}
        (SparseSet.new nfa.states.size) hwf hsz hsum hrev hv' (by show span.start ≤ input.end; exact hle) hsl hnw rfl hq
  have hOk2 : S2.Ok nfa := by
    rw [hS2']
    exact (startBuilder_spec nfa nfa.startUnanchored st' {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hsl).2.2.1
  have hk2 : input.start ≤ span.start ∧ span.start ≤ input.end := ⟨by omega, hle⟩
  rcases Nat.eq_or_lt_of_le hjump with hkk | hkk
  · -- `k = span.start`: the same threads and record
    rcases hS2 with ⟨-, rfl⟩ | -
    · exact ⟨th, rs, by rw [← hkk]; exact hrep⟩
    · refine ⟨th, rs, ?_⟩
      rw [← hkk]
      obtain ⟨st, hSst⟩ := hS
      have hlookS : LookOk nfa input k S := hrep.look
      have heq := recomp_start_eq nfa input k st st' hwf hsz hpre hsum hrev hv
        (by have := hv.end_le; omega) (by rw [← hSst]; exact hlookS) (by rw [← hS2', hkk]; exact hlook2)
      refine
        { pos_range := hpos
          ok := hOk2
          ids := ?_
          alive := ?_
          threads := hrep.threads
          closed := hrep.closed
          record := hrep.record
          covers := hrep.covers
          look := by rw [hkk]; exact hlook2
          accounted := hrep.accounted
          prefix_last := ?_
          noprefix := fun _ h => by simp at h }
      · rw [hS2', ← heq, ← hSst]; exact hrep.ids
      · intro hanchF _
        have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
          intro h
          have : nfa.isAlwaysStartAnchored = true := by
            unfold NFA.isAlwaysStartAnchored; exact (stateID_beq_iff _ _).mpr h
          rw [hanch, this] at hanchF; exact absurd hanchF (by simp)
        exact ustart_prefix nfa S2 hwf hsz hpre hne ⟨st', hS2'⟩
      · intro hne _
        rw [hS2']
        exact start_prefix_last nfa st' _ hwf hsz hpre hne
  · -- `k < span.start`
    have hkey : ∀ pid s e, nfa.InputMatchH input pid s e → s ≤ k → k ≤ e → False := by
      intro pid s e hm hsk hke
      have hanch' := NFA.anch_start hv hno hsa hanch hm
      obtain ⟨hs1, hend, hacc⟩ := hm
      rw [hno] at hacc
      obtain ⟨q, hq', p1, hu⟩ := match_cut nfa input pid s e k hsk hke hend hacc
      rcases hrep.covers s q hs1 (by omega) hanch' hq' p1 hu with ⟨s', hmem, -⟩ | ⟨r, hr, -⟩
      · obtain ⟨pid', e', he', m, hp, hm'⟩ := hu
        have hacc' : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid' k e' :=
          ⟨m, (hfresh (q, s') hmem).trans hp, hm'⟩
        exact hskip0 k hk.1 hkk ⟨pid', e', hpos.1, he', by rw [hno]; exact hacc'⟩
      · rw [hrs] at hr; cases hr
    have hold : ∀ s q, input.start ≤ s → s < span.start → nfa.isCaptureState q = false →
        NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, span.start) →
        nfa.Useful input q span.start → False := by
      intro s q hs1 hs2 _ hp hu
      obtain ⟨pid, e, he, m, hp2, hm⟩ := hu
      have hm' : nfa.InputMatchH input pid s e := ⟨hs1, he, by rw [hno]; exact ⟨m, hp.trans hp2, hm⟩⟩
      have hle2 := NFA.Path.pos_le hp2
      by_cases hsk : s ≤ k
      · exact hkey pid s e hm' hsk (by omega)
      · exact hskip0 s (by omega) hs2 ⟨pid, e, hm'⟩
    have hacc : ∀ pid s e, nfa.InputMatchH input pid s e → span.start ≤ e := by
      intro pid s e hm
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have hse := hm.start_le
      by_cases hsk : s ≤ k
      · by_cases hek : e < k
        · obtain ⟨r, hr, -⟩ := hrep.accounted pid s e hm hek
          rw [hrs] at hr; cases hr
        · exact hkey pid s e hm hsk (by omega)
      · exact hskip0 s (by omega) (by omega) ⟨pid, e, hm⟩
    obtain ⟨th2, hth2⟩ := startRep nfa input anch span.start st' hwf hsz hpre hsum hrev hv hno hsa hanch hk2
      (by rw [← hS2']; exact hlook2) hold hacc
    exact ⟨th2, none, by rw [hS2']; exact hth2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.jump_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jump_rep

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem deadId_untagged (dfa : DFA) (hdfa : dfa.Wf) : dfa.deadId.asUsizeUntagged = dfa.stride := by
  have h4 := hdfa.facts.2.2.2.2.2
  have hM : LazyStateID.MAX < 2^27 := by decide
  unfold DFA.deadId
  rw [LazyStateID.untagged_toDead, LazyStateID.untagged_eq]
  have e : (1 <<< dfa.stride2) = dfa.stride := rfl
  rw [e, LazyStateID.newUnchecked_val _ (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem deadId_unknown (dfa : DFA) (hdfa : dfa.Wf) : dfa.deadId.isUnknown = false := by
  have h4 := hdfa.facts.2.2.2.2.2
  have hM : LazyStateID.MAX < 2^27 := by decide
  unfold DFA.deadId
  have e : (1 <<< dfa.stride2) = dfa.stride := rfl
  rw [e, LazyStateID.isUnknown_eq, LazyStateID.toDead_val, LazyStateID.newUnchecked_val _ (by omega),
    Nat.testBit_or]
  have : Nat.testBit dfa.stride 31 = false := Nat.testBit_lt_two_pow (by omega)
  rw [this]; decide

theorem nextState_dead (dfa : DFA) (c : Cache) (b : UInt8) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (dfa.nextState dfa.deadId b).runOn c = (.ok dfa.deadId, c) := by
  have hcl := hdfa.facts.2.1 b
  have hsent := (hc.sentinels.2.2.2 (dfa.classes.get b).toNat (by omega)).2.1
  unfold DFA.nextState
  simp only [runOn_bind, runOn_get, deadId_untagged dfa hdfa, hsent]
  simp only [deadId_unknown dfa hdfa]
  rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.nextState_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nextState_dead

theorem succ_match (nfa : NFA) (kind : MatchKind) (S : State) (u : Util.Alphabet.Unit) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hkind : kind = .leftmostFirst) (hS : S.Ok nfa) :
    (succState nfa kind S u).isMatch = ((recomp nfa S u).find? nfa.isMatchState).isSome ∧
      ∀ m pid, (recomp nfa S u).find? nfa.isMatchState = some m → nfa.state m = .match pid →
        (succState nfa kind S u).matchPattern 0 = pid := by
  have hN : (SparseSet.new nfa.states.size).Wf nfa.states.size := (sparseSet_new_wf _ hsz).1
  unfold succState
  exact next_head nfa kind (SparseSets.new nfa.states.size) {} S u StateBuilderEmpty.new
    (fun r => r.1.toState.isMatch = ((recomp nfa S u).find? nfa.isMatchState).isSome ∧
      ∀ m pid, (recomp nfa S u).find? nfa.isMatchState = some m → nfa.state m = .match pid →
        r.1.toState.matchPattern 0 = pid)
    hwf hsz hS hN hN rfl (fun s1 s2 stk h1 h2 _ h4 hm => by
      obtain ⟨-, -, -, -, -, hM, hP⟩ := nextTail_state nfa kind u s1 s2 stk hwf hsz hkind h1 h2 h4
      rw [hm] at hM hP
      exact ⟨hM, hP⟩)

theorem pid_zero (p : PatternID) (h : p.asUsize < 1) : p = PatternID.ZERO := by
  obtain ⟨⟨a⟩⟩ := p
  simp only [PatternID.asUsize, SmallIndex.asUsize, PatternID.ZERO, SmallIndex.ZERO] at h ⊢
  have : a = 0 := UInt32.toNat_inj.mp (by simp; omega)
  rw [this]

theorem step_rep (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false)
    (hq1 : k + 1 < input.haystack.size → dfa.quitset.contains input.haystack[k + 1]! = false) :
    ∃ th rs, Rep dfa.nfa input anch (k + 1) (dfa.getCachedState c j)
      (if j.isMatch then some (HalfMatch.new (dfa.matchPattern c j 0) k) else mat) th rs := by
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨hjok, -, hjn⟩ := hnext
  obtain ⟨hjq, hju, b', hcl, hqb', hT⟩ := hjn hq
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hS := hrep.ok
  generalize hSg : dfa.getCachedState c sid = S at hrep hT hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  have hq' : dfa.nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80) := by
    intro hw
    have h80 : ∀ x : UInt8, dfa.quitset.contains x = false → x < 0x80 := by
      intro x hx
      by_cases hn : x < 0x80
      · exact hn
      · have h80 : (0x80 : UInt8) ≤ x := by
          rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hn; omega
        have := hN.hquit hw x h80
        rw [hx] at this; exact absurd this (by decide)
    exact ⟨h80 _ hq, fun h => h80 _ (hq1 h)⟩
  obtain ⟨-, -, -, th', rs', hrep'⟩ := next_rep dfa.nfa dfa.config.getMatchKind input anch k _ mat th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hN.hkind hv hno hN.hsa hanch hk hq'
    hnew hnew rfl hrep
  rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz] at hrep'
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hrep' hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hTok : (dfa.getCachedState c j).Ok dfa.nfa := by
    rw [hT]; exact next_ok _ _ _ _ hN.hwf hN.hsz hS
  have hjm : j.isMatch = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch := by
    have h := Bool.eq_iff_iff.mpr hjok.2.2.1
    rw [hT] at h
    rw [h, heq.2.1]
  have hpat : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = true →
      dfa.matchPattern c j 0 = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).matchPattern 0 := by
    intro hm
    unfold DFA.matchPattern
    by_cases h1 : (dfa.patternLen == 1) = true
    · simp only [h1, ↓reduceIte]
      have hr' := hrep'.record
      simp only [hm, ↓reduceIte] at hr'
      rcases hr' with ⟨h, -⟩ | ⟨r, p, e, hme, -, hIM, -⟩
      · exact absurd h (by simp)
      · have hp : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).matchPattern 0 = p := by
          exact congrArg HalfMatch.pattern (Option.some.inj hme)
        simp only [NFA.InputMatchH, hno] at hIM
        have := hN.hpid _ _ _ _ _ hIM.2.2
        rw [hp]
        exact (pid_zero p (by have := beq_iff_eq.mp h1; omega)).symm
    · have h1' : (dfa.patternLen == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      rw [hT]
      obtain ⟨hm1, hP1⟩ := succ_match dfa.nfa dfa.config.getMatchKind S (.u8 b) hN.hwf hN.hsz hN.hkind hS
      obtain ⟨-, hP2⟩ := succ_match dfa.nfa dfa.config.getMatchKind S (.u8 b') hN.hwf hN.hsz hN.hkind hS
      have hrc : recomp dfa.nfa S (.u8 b) = recomp dfa.nfa S (.u8 b') :=
        recomp_congr dfa.nfa S S (.u8 b) (.u8 b') hN.hsum hS rfl rfl (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
          (Or.inr ⟨b, b', rfl, rfl, hab⟩)
      rw [hm1] at hm
      obtain ⟨m, hmf⟩ := Option.isSome_iff_exists.mp hm
      have hms := List.find?_some hmf
      obtain ⟨pid, hpid⟩ : ∃ pid, dfa.nfa.state m = .match pid := by
        revert hms
        simp only [NFA.isMatchState]
        cases dfa.nfa.state m <;> simp
      rw [hP1 m pid hmf hpid, hP2 m pid (hrc ▸ hmf) hpid]
  have hr := rep_equiv dfa.nfa input anch (k + 1) _ _ _ th' rs' hN.hsum hN.hrev hTok (by rw [hT]; exact heq) hrep'
  refine ⟨th', rs', ?_⟩
  rw [hjm]
  by_cases hm : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = true
  · simp only [hm, ↓reduceIte, hpat hm] at hr ⊢; exact hr
  · simp only [hm] at hr ⊢; exact hr

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_rep

theorem ustart_nomatch (nfa : NFA) (S : State) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT)
    (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st) : S.isMatch = false := by
  obtain ⟨st, rfl⟩ := hS
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  have := startBuilder_spec nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hwf.unanchored_lt
  rw [← this.2.2.2.2]; exact this.2.2.2.1

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17d2a: `compileStarts` for any `hpre` =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

theorem compileStarts_decompAny (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hrevc : comp.config.getReverse = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    ∃ (s0 s1 s2 : Nfa.Thompson.Builder) (pr ca : ThompsonRef) (anch : Bool),
      (∃ l, s0 = { b0 with sizeLimit := l }) ∧
      (anch = true ↔ comp.config.getUnanchoredPrefix = false ∨
        ∀ e ∈ exprs.toList, e.properties.lookSetPrefix.contains .start = true) ∧
      (if anch then Compiler.cEmpty s0 else comp.cAtLeast (RegexSyntax.Hir.dot .anyByte) false 0 s0) = .ok (pr, s1) ∧
      Compiler.cAltIter (exprs.map comp.compilePattern) s1 = .ok (ca, s2) ∧
      Nfa.Thompson.Builder.patch pr.end ca.start s2 = .ok (PUnit.unit, b) ∧ a = ca.start ∧ u = pr.start := by
  unfold Compiler.compileStarts at h
  simp only [hrevc, Bool.false_eq_true, ↓reduceIte] at h
  rw [Compiler.bind_ok] at h
  obtain ⟨_, s0, h0, h⟩ := h
  have hiff : ((!comp.config.getUnanchoredPrefix ||
      exprs.all fun a => a.properties.lookSetPrefix.contains RegexSyntax.Hir.Look.start) = true) ↔
      (comp.config.getUnanchoredPrefix = false ∨
        ∀ e ∈ exprs.toList, e.properties.lookSetPrefix.contains .start = true) := by
    simp only [Array.all_eq_true_iff_forall_mem, Array.mem_toList_iff, Bool.or_eq_true, Bool.not_eq_true']
  generalize hc : (!comp.config.getUnanchoredPrefix ||
      exprs.all fun a => a.properties.lookSetPrefix.contains RegexSyntax.Hir.Look.start) = c at h hiff
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pr, s1, h1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨ca, s2, h2, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [Compiler.pure_ok] at h
    obtain ⟨h4, h5⟩ := h
    injection h4 with h4a h4b
    subst h5
    exact ⟨s0, s1, s2, pr, ca, false, ⟨_, Compiler.setSizeLimit_ok h0⟩, hiff, by simpa using h1, h2, h3, h4a, h4b⟩
  · simp only [↓reduceIte] at h
    rw [Compiler.bind_ok] at h
    obtain ⟨pr, s1, h1, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨ca, s2, h2, h⟩ := h
    rw [Compiler.bind_ok] at h
    obtain ⟨_, s3, h3, h⟩ := h
    rw [Compiler.pure_ok] at h
    obtain ⟨h4, h5⟩ := h
    injection h4 with h4a h4b
    subst h5
    exact ⟨s0, s1, s2, pr, ca, true, ⟨_, Compiler.setSizeLimit_ok h0⟩, hiff, by simpa using h1, h2, h3, h4a, h4b⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_decompAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_decompAny

theorem compileStarts_closedAny (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    Nfa.Thompson.Builder.Closed b.states ∧ Nfa.Thompson.Builder.GotoEnds b.states ∧ Nfa.Thompson.Builder.SparseSorted b.states ∧
      a.asUsize < b.states.size ∧ u.asUsize < b.states.size ∧
      (comp.config.getUnanchoredPrefix = false → b.states[u.asUsize]? = some (Nfa.Thompson.Builder.State.empty a)) := by
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, rfl, rfl⟩ :=
    compileStarts_decompAny comp exprs hrevc h
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, hlm1, hpat1', hsp1', hnomatch, hss1, hPF, hPG, hPlast⟩ :=
    Compiler.prefix_bundle comp anch hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  have hitS : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (m : BuilderM ThompsonRef)
      (a a' : Nfa.Thompson.Builder) (ra : ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m → a.reverse = false →
      a.patternId = none → a.startPatterns.size = s1.startPatterns.size + i → m a = .ok (ra, a') →
      Nfa.Thompson.Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (Compiler.startsR exprs lm hay hs i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Nfa.Thompson.Builder.SparseSorted a.states → Nfa.Thompson.Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Nfa.Thompson.Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 ∧
        a'.startPatterns = a.startPatterns.push ra.start ∧ Compiler.pidQ a.startPatterns.size := by
    intro lm hay hs i m a a' ra hm hr hp hsz hrun
    obtain ⟨e, he, rfl⟩ : ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      simpa [Array.getElem?_map] using hm
    have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
    obtain ⟨-, hacc, hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz'⟩ :=
      Compiler.compilePattern_member comp lm hay hs e hwe hrevc hr hrun
    obtain ⟨-, hsp', -⟩ := Compiler.compilePattern_accepting comp lm hay hs e hwe hrevc hr hp hrun
    have hia : a.startPatterns.size = i := by rw [hsz, hsp1]; simp
    refine ⟨hacc.congr (fun pid x y => ?_), hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz', hsp',
      Compiler.compilePattern_pid comp e hp hrun⟩
    rw [hia]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨e, he, h1, h2, h3⟩
    · rintro ⟨e', he', h1, h2, h3⟩
      rw [he] at he'
      cases he'
      exact ⟨h1, h2, h3⟩
  obtain ⟨hAcc, hG2, hF2, hV2, hL2, hP2, ⟨hX0, hPat2, hSz2⟩, hid2, hmem2⟩ :=
    Compiler.Compiler.cAltIter_acceptingS default ByteArray.empty 0 (exprs.map comp.compilePattern)
      (Compiler.startsR exprs default ByteArray.empty 0) Compiler.pidQ hrev1 hpat1
      (hitS default ByteArray.empty 0) hca
  obtain ⟨X, hXca, hXrng, hXcl⟩ := hX0
  obtain ⟨hbst, -, -⟩ := Nfa.Thompson.Builder.patch_meta hpatch
  have hNa := hAcc.start_mem
  have hbsz : b.states.size = s2.states.size := by rw [hbst, Nfa.Thompson.Builder.patchAt_size]
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  have hagr : ∀ u, u ≠ 0 → b.states[u]? = s2.states[u]? := by
    intro u hu
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifNeg (Ne.symm hu)]
  have hagP : ∀ u, u < s1.states.size → b.states[u]? = (Nfa.Thompson.Builder.patchAt s1.states pr.end ca.start)[u]? := by
    intro u hu
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, Nfa.Thompson.Builder.patchAt_getElem?, hF2 u hu]
  have hclP : ∀ u, u < s1.states.size → ∀ st, b.states[u]? = some st → ∀ n ∈ st.succs,
      n.asUsize < s1.states.size ∨ n = ca.start := by
    intro u hu st hst n hn
    rw [hagP u hu] at hst
    rcases (hPF default ByteArray.empty 0).closed ca.start u (Nat.zero_le _) hu st hst n hn with h | h
    · exact Or.inl h.2
    · exact Or.inr h
  have hclosed : Nfa.Thompson.Builder.Closed b.states := by
    intro sid st hst n hn
    rw [hbsz]
    by_cases hlt : sid < s1.states.size
    · rcases hclP sid hlt st hst n hn with h | h
      · omega
      · rw [h]; omega
    · have hne : sid ≠ 0 := by omega
      rw [hagr sid hne] at hst
      have : sid < s2.states.size := by
        have := (Array.getElem?_eq_some_iff.1 hst).1
        omega
      rcases hAcc.closed sid st (by omega) this hst n hn with h | h
      · omega
      · omega
  have hXpath : ∀ x z, Nfa.Thompson.Builder.GotoPath b.states x z → X x → X z := by
    intro x z hp
    induction hp with
    | refl x => exact id
    | step x y z hg hp2 ih =>
      intro hx
      apply ih
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hg
      have hxr := hXrng x hx
      rw [hagr x.asUsize (by omega)] at hst
      exact hXcl x hx st hst y (Nfa.Thompson.Builder.goto_mem_succs hgs)
  have hnotca : ¬ Nfa.Thompson.Builder.InRange 0 s1.states.size ca.start := fun h => by
    have := hNa.1; have := h.2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hclosed
  · -- GotoEnds
    have hmemb : ∀ (i : Nat) (m : BuilderM ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m →
        ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      intro i m hm
      simpa [Array.getElem?_map] using hm
    have hAG : Nfa.Thompson.Builder.GotoEndsIn b.states s1.states.size s2.states.size := by
      have hgf := Compiler.cAltIter_goto (exprs.map comp.compilePattern) (fun i m a a' ra hm hr hrun => by
        obtain ⟨e, he, rfl⟩ := hmemb i m hm
        have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
        obtain ⟨hpat0, hacc, hmatch, hg, hfr, hrv, -⟩ :=
          Compiler.compilePattern_member comp default ByteArray.empty 0 e hwe hrevc hr hrun
        exact ⟨Compiler.compilePattern_goto comp e hwe hrevc hr hpat0 hrun, hmatch, hacc.start_mem,
          fun u st h1 h2 h3 n hn => hacc.closed u st h1 h2 h3 n hn, hg, hfr, hrv⟩) hrev1 hN1 hca
      have h0 : StateID.ZERO.asUsize = 0 := rfl
      have := hgf .ZERO (fun hz => by have := hz.1; omega)
      rw [hid2] at this
      exact this.congr (fun u h1 h2 => hagr u (by omega))
    have hCa : Nfa.Thompson.Builder.GotoReach b.states 0 s2.states.size ca.start := by
      obtain ⟨z, hzp, hz⟩ := hAG ca.start ⟨hNa.1, hNa.2⟩
      have hXz : X z := hXpath ca.start z (Nfa.Thompson.Builder.GotoPath_of_in hzp) hXca
      have hzr := hXrng z hXz
      refine ⟨z, hzp.mono (fun y hy => ⟨Nat.zero_le _, hy.2⟩), ?_⟩
      rcases hz with hz | ⟨y, hy, hny⟩
      · exact Or.inl hz
      · exfalso
        apply hny
        obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
        rw [hagr z.asUsize (by omega)] at hst
        have := hXrng y (hXcl z hXz st hst y (Nfa.Thompson.Builder.goto_mem_succs hgs))
        exact ⟨this.1, this.2⟩
    have hPre : ∀ x, Nfa.Thompson.Builder.InRange 0 s1.states.size x → Nfa.Thompson.Builder.GotoReach b.states 0 s2.states.size x := by
      refine Nfa.Thompson.Builder.GotoEndsIn.liftX (W' := Nfa.Thompson.Builder.patchAt s1.states pr.end ca.start) (a := 0)
        (b := s1.states.size) (lo := 0) (hi := s2.states.size) (X := ca.start) ⟨Nat.le_refl _, by omega⟩
        (hPG ca.start hnotca) (fun u _ hu => hagP u hu) ?_ (fun _ => hCa)
      intro u _ hu st hst n hn
      rcases hclP u hu st hst n hn with h | h
      · exact Or.inl ⟨Nat.zero_le _, h⟩
      · exact Or.inr h
    have hAlt : ∀ x, Nfa.Thompson.Builder.InRange s1.states.size s2.states.size x →
        Nfa.Thompson.Builder.GotoReach b.states 0 s2.states.size x := by
      refine Nfa.Thompson.Builder.GotoEndsIn.lift (W := b.states) (W' := b.states) (a := s1.states.size)
        (b := s2.states.size) (lo := 0) (hi := s2.states.size) ⟨Nat.zero_le _, Nat.le_refl _⟩ hAG
        (fun _ _ _ => rfl) ?_
      intro z y hz hy hny
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
      rw [hagr z.asUsize (by have := hz.1; omega)] at hst
      rcases hAcc.closed z.asUsize st hz.1 hz.2 hst y (Nfa.Thompson.Builder.goto_mem_succs hgs) with h | h
      · exact absurd h hny
      · right; exact hPre y ⟨Nat.zero_le _, by omega⟩
    have hGE : Nfa.Thompson.Builder.GotoEndsIn b.states 0 b.states.size := by
      rw [hbsz]
      intro x hx
      by_cases hxl : x.asUsize < s1.states.size
      · exact hPre x ⟨Nat.zero_le _, hxl⟩
      · exact hAlt x ⟨by omega, hx.2⟩
    exact Nfa.Thompson.Builder.GotoEnds_of_ends hclosed hGE
  · -- SparseSorted
    rw [hbst]
    exact (hP2 hss1).patchAt _ _
  · rw [hbsz]; exact hNa.2
  · rw [hbsz]; omega
  · intro hpre
    rcases hPlast with ⟨hat, h0⟩ | ⟨haf, x, h0⟩
    · rw [hpr0, hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifPos rfl, hF2 0 hN1, h0]
      simp [Nfa.Thompson.Builder.patchState]
    · exact absurd (hanch.2 (Or.inl hpre)) (by simp [haf])

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_closedAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_closedAny

theorem build_noPrefix (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    (hpre : comp.config.getUnanchoredPrefix = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) (nfa : NFA) (hbuild : b.build a u = .ok nfa) :
    nfa.startAnchored = nfa.startUnanchored := by
  obtain ⟨hcl, hge, -, -, -, hu⟩ := compileStarts_closedAny comp exprs hwf hrevc hb0 h
  have hsz := Compiler.compileStarts_size comp exprs hwf hrevc hb0.2.2.2 (by rw [hb0.1]; exact Nat.zero_le _) h
  obtain ⟨rm, -, hsa, hsu, -, -, -, -, -, hgo, -⟩ :=
    Nfa.Thompson.Builder.build_shape b a u nfa hbuild hcl hge hsz
  have hg := hgo u.asUsize _ (hu hpre)
  simp only [Nfa.Thompson.Builder.State.goto] at hg
  rw [hsa, hsu]
  exact hg.symm

/-- info: 'Leangrep.RegexAutomata.Hybrid.build_noPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms build_noPrefix

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17d2b1: the builder states of the unanchored prefix =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

/-- A `StateID` whose index is `0` is `StateID.ZERO`. -/
theorem stateID_zero_of {s : StateID} (h : s.asUsize = 0) : s = StateID.ZERO := by
  obtain ⟨⟨v⟩⟩ := s
  have : v = 0 := by
    have h' : v.toNat = 0 := h
    exact UInt32.toNat_inj.1 (by simpa using h')
  subst this; rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.stateID_zero_of' does not depend on any axioms -/
#guard_msgs in
#print axioms stateID_zero_of

/-- The alternation `cAltIter` leaves, from a state `s1` with no pattern yet: its start is past `s1`'s states and in the range
of its states, and it keeps every state of `s1` as it was. (`compileStarts_closedAny`'s `hitS` and `hF2`.) -/
theorem compileStarts_altFrame (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    {s1 s2 : Nfa.Thompson.Builder} {ca : ThompsonRef}
    (hrev1 : s1.reverse = false) (hpat1 : s1.patternId = none) (hsp1 : s1.startPatterns = #[])
    (hca : Compiler.cAltIter (exprs.map comp.compilePattern) s1 = .ok (ca, s2)) :
    s1.states.size ≤ ca.start.asUsize ∧ ca.start.asUsize < s2.states.size ∧
      (∀ u, u < s1.states.size → s2.states[u]? = s1.states[u]?) := by
  have hitS : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (m : BuilderM ThompsonRef)
      (a a' : Nfa.Thompson.Builder) (ra : ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m → a.reverse = false →
      a.patternId = none → a.startPatterns.size = s1.startPatterns.size + i → m a = .ok (ra, a') →
      Nfa.Thompson.Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (Compiler.startsR exprs lm hay hs i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Nfa.Thompson.Builder.SparseSorted a.states → Nfa.Thompson.Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Nfa.Thompson.Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 ∧
        a'.startPatterns = a.startPatterns.push ra.start ∧ Compiler.pidQ a.startPatterns.size := by
    intro lm hay hs i m a a' ra hm hr hp hsz hrun
    obtain ⟨e, he, rfl⟩ : ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      simpa [Array.getElem?_map] using hm
    have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
    obtain ⟨-, hacc, hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz'⟩ :=
      Compiler.compilePattern_member comp lm hay hs e hwe hrevc hr hrun
    obtain ⟨-, hsp', -⟩ := Compiler.compilePattern_accepting comp lm hay hs e hwe hrevc hr hp hrun
    have hia : a.startPatterns.size = i := by rw [hsz, hsp1]; simp
    refine ⟨hacc.congr (fun pid x y => ?_), hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz', hsp',
      Compiler.compilePattern_pid comp e hp hrun⟩
    rw [hia]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨e, he, h1, h2, h3⟩
    · rintro ⟨e', he', h1, h2, h3⟩
      rw [he] at he'
      cases he'
      exact ⟨h1, h2, h3⟩
  obtain ⟨hAcc, -, hF2, -⟩ :=
    Compiler.Compiler.cAltIter_acceptingS default ByteArray.empty 0 (exprs.map comp.compilePattern)
      (Compiler.startsR exprs default ByteArray.empty 0) Compiler.pidQ hrev1 hpat1
      (hitS default ByteArray.empty 0) hca
  exact ⟨hAcc.start_mem.1, hAcc.start_mem.2, hF2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_altFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_altFrame

theorem compileStarts_prefixStates (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) (x y : StateID)
    (hu : b.states[u.asUsize]? = some (Nfa.Thompson.Builder.State.unionReverse #[x, y])) :
    u.asUsize = 0 ∧ y = a ∧ x.asUsize = 2 ∧ b.states[1]? = some (Nfa.Thompson.Builder.State.empty .ZERO) ∧
      (∃ t : Transition, b.states[2]? = some (Nfa.Thompson.Builder.State.sparse #[t]) ∧ t.start = 0 ∧ t.end = 255 ∧
        t.next.asUsize = 1) ∧ 3 ≤ a.asUsize := by
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, rfl, rfl⟩ :=
    compileStarts_decompAny comp exprs hrevc h
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, -, hpat1', hsp1', -, -, -, -, hPlast⟩ :=
    Compiler.prefix_bundle comp anch hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  obtain ⟨hNa1, hNa2, hF2⟩ := compileStarts_altFrame comp exprs hwf hrevc hrev1 hpat1 hsp1 hca
  obtain ⟨hbst, -, -⟩ := Nfa.Thompson.Builder.patch_meta hpatch
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  have hb0' : b.states[0]? = (s1.states[0]?).map (Nfa.Thompson.Builder.patchState ca.start) := by
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifPos rfl, hF2 0 hN1]
  have hbk : ∀ k, k ≠ 0 → k < s1.states.size → b.states[k]? = s1.states[k]? := by
    intro k hk hlt
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifNeg (Ne.symm hk), hF2 k hlt]
  cases anch
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
    obtain ⟨cls, hcls, p, hdot⟩ := Compiler.dot_anyByte
    unfold Compiler.cAtLeast at hpr
    simp only [beq_self_eq_true, ite_true] at hpr
    have hmin : Option.any (fun x => decide (x > 0)) (RegexSyntax.Hir.dot .anyByte).properties.minimumLen = true := by decide
    simp only [hmin, ite_true, Bool.false_eq_true, ite_false] at hpr
    rw [Compiler.bind_ok] at hpr
    obtain ⟨un, t1, h1, hpr⟩ := hpr
    rw [Compiler.bind_ok] at hpr
    obtain ⟨cr, t2, h2, hpr⟩ := hpr
    rw [Compiler.bind_ok] at hpr
    obtain ⟨_, t3, hp1, hpr⟩ := hpr
    rw [Compiler.bind_ok] at hpr
    obtain ⟨_, t4, hp2, hpr⟩ := hpr
    rw [Compiler.pure_ok] at hpr
    obtain ⟨hr, hs'⟩ := hpr
    subst hr; subst hs'
    rw [Nfa.Thompson.Builder.addUnionReverse_eq] at h1
    obtain ⟨hU, hun, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h1
    rw [hdot, Compiler.c.eq_3] at h2
    unfold Compiler.cByteClass at h2
    rw [Compiler.bind_ok] at h2
    obtain ⟨en, t5, h5, h2⟩ := h2
    rw [Compiler.bind_ok] at h2
    obtain ⟨sp, t6, h6, h2⟩ := h2
    rw [Compiler.pure_ok] at h2
    obtain ⟨hcr, ht2⟩ := h2
    subst hcr; subst ht2
    rw [Nfa.Thompson.Builder.addEmpty_eq] at h5
    obtain ⟨hE, hen, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h5
    rw [Nfa.Thompson.Builder.addSparse_eq] at h6
    obtain ⟨hS, hsp, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h6
    obtain ⟨hs3, -, -⟩ := Nfa.Thompson.Builder.patch_meta hp1
    obtain ⟨hs4, -, -⟩ := Nfa.Thompson.Builder.patch_meta hp2
    have hun0 : un.asUsize = 0 := by rw [hun, hs0s]; rfl
    have hen1 : en.asUsize = 1 := by rw [hen, hU, hs0s]; rfl
    have hsp2 : sp.asUsize = 2 := by rw [hsp, hE, hU, hs0s]; rfl
    have hunz := stateID_zero_of hun0
    have hs1 : s1.states = #[Nfa.Thompson.Builder.State.unionReverse #[sp], .empty un,
        .sparse #[{ start := 0, «end» := 255, next := en }]] := by
      rw [hs4, hs3, hS, hE, hU, hs0s]
      simp only [Nfa.Thompson.Builder.patchAt, hcls, hun0, hen1]
      simp [Array.modify, Array.modifyM, Nfa.Thompson.Builder.patchState]
    have hsz3 : s1.states.size = 3 := by rw [hs1]; rfl
    have hb0'' : b.states[0]? = some (Nfa.Thompson.Builder.State.unionReverse #[sp, ca.start]) := by
      rw [hb0', hs1]; simp [Nfa.Thompson.Builder.patchState]
    have hu' := hu
    simp only [hun0, hb0''] at hu'
    simp only [Option.some.injEq, Nfa.Thompson.Builder.State.unionReverse.injEq, Array.mk.injEq,
      List.cons.injEq, and_true] at hu'
    obtain ⟨rfl, rfl⟩ := hu'
    refine ⟨hun0, rfl, hsp2, ?_, ⟨{ start := 0, «end» := 255, next := en }, ?_, rfl, rfl, hen1⟩, by omega⟩
    · rw [hbk 1 (by omega) (by omega), hs1, hunz]; rfl
    · rw [hbk 2 (by omega) (by omega), hs1]; rfl
  · exfalso
    rcases hPlast with ⟨-, h0⟩ | ⟨haf, x, h0⟩
    · rw [hpr0] at hu
      rw [hb0', h0] at hu
      simp [Nfa.Thompson.Builder.patchState] at hu
    · exact absurd haf (by simp)

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_prefixStates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_prefixStates

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17d2b2: the alternation's closure and its start =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

/-- What `cAltIter` needs of each member `m` run from a builder `a` with no pattern: the start is in the range the member
pushed, it ends at a `match` state, it keeps the old states, its new states have their edges in its range, and it pushes
its start as one more start pattern. -/
def AltHit (s : Nfa.Thompson.Builder) (it : Array (BuilderM ThompsonRef)) : Prop :=
  ∀ (i : Nat) (m : BuilderM ThompsonRef) (a a' : Nfa.Thompson.Builder) (ra : ThompsonRef), it[i]? = some m →
    a.reverse = false → a.patternId = none → a.startPatterns.size = s.startPatterns.size + i →
    m a = .ok (ra, a') →
    (a.states.size ≤ ra.start.asUsize ∧ ra.start.asUsize < a'.states.size) ∧
      (∃ pid, a'.states[ra.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid)) ∧
      a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
      a'.reverse = a.reverse ∧
      (∀ (u : Nat) (st : Nfa.Thompson.Builder.State), a.states.size ≤ u → u < a'.states.size →
        a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
      a'.patternId = none ∧ a'.startPatterns = a.startPatterns.push ra.start

/-- The members of `compileStarts`' alternation meet `AltHit` (`compileStarts_altFrame`'s `hitS`). -/
theorem altHit (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
    (s : Nfa.Thompson.Builder) :
    AltHit s (exprs.map comp.compilePattern) := by
  intro i m a a' ra hm hr hp hsz hrun
  obtain ⟨e, he, rfl⟩ : ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
    simpa [Array.getElem?_map] using hm
  have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
  obtain ⟨-, hacc, hmatch, hg, hfr, hrv, -, -, hcl, hpat', -⟩ :=
    Compiler.compilePattern_member comp default ByteArray.empty 0 e hwe hrevc hr hrun
  obtain ⟨-, hsp', -⟩ := Compiler.compilePattern_accepting comp default ByteArray.empty 0 e hwe hrevc hr hp hrun
  exact ⟨hacc.start_mem, hmatch, hg, hfr, hrv, hcl, hpat', hsp'⟩

/-- The invariant of `cAltIter`'s loop for the exported closure: after `k` members are in the union `un` (ending at `en`),
the states from `n` on (the alternation's range) have their edges in the range and not at `en`, `un` is the union of the start
patterns, and `en` is the unpatched `empty` state. -/
def AltFin (n : Nat) (un en : StateID) (k : Nat) (st : Nfa.Thompson.Builder) : Prop :=
  st.reverse = false ∧ st.patternId = none ∧ st.startPatterns.size = k ∧
  n ≤ un.asUsize ∧ un.asUsize < st.states.size ∧ n ≤ en.asUsize ∧ en.asUsize < st.states.size ∧
  un.asUsize ≠ en.asUsize ∧
  st.states[un.asUsize]? = some (Nfa.Thompson.Builder.State.union st.startPatterns) ∧
  st.states[en.asUsize]? = some (Nfa.Thompson.Builder.State.empty .ZERO) ∧ n ≤ st.states.size ∧
  (∀ (u : Nat) (stu : Nfa.Thompson.Builder.State), n ≤ u → u < st.states.size → u ≠ en.asUsize →
    st.states[u]? = some stu → ∀ m ∈ stu.succs, n ≤ m.asUsize ∧ m.asUsize < st.states.size ∧ m.asUsize ≠ en.asUsize)

theorem AltFin.step {n : Nat} {un en : StateID} {k : Nat} {st st2 st3 st4 : Nfa.Thompson.Builder}
    {c : ThompsonRef} {pid : PatternID}
    (hI : AltFin n un en k st)
    (hsm : st.states.size ≤ c.start.asUsize ∧ c.start.asUsize < st2.states.size)
    (hM : st2.states[c.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid))
    (_hg : st.states.size ≤ st2.states.size)
    (hF : ∀ u, u < st.states.size → st2.states[u]? = st.states[u]?)
    (hV : st2.reverse = st.reverse)
    (hC : ∀ (u : Nat) (stc : Nfa.Thompson.Builder.State), st.states.size ≤ u → u < st2.states.size →
      st2.states[u]? = some stc → ∀ m ∈ stc.succs, st.states.size ≤ m.asUsize ∧ m.asUsize < st2.states.size)
    (hPI : st2.patternId = none) (hSP : st2.startPatterns = st.startPatterns.push c.start)
    (hp3 : Nfa.Thompson.Builder.patch un c.start st2 = .ok (PUnit.unit, st3))
    (hp4 : Nfa.Thompson.Builder.patch c.end en st3 = .ok (PUnit.unit, st4)) :
    AltFin n un en (k + 1) st4 := by
  obtain ⟨hrev, hpat, hcnt, hnun, hunlt, hnen, henlt, hne, hun, hen, hng, hcl⟩ := hI
  obtain ⟨hs3, hr3, -⟩ := Nfa.Thompson.Builder.patch_meta hp3
  obtain ⟨hs4, hr4, -⟩ := Nfa.Thompson.Builder.patch_meta hp4
  obtain ⟨hpa3, hqa3⟩ := Nfa.Thompson.Builder.patch_fields hp3
  obtain ⟨hpa4, hqa4⟩ := Nfa.Thompson.Builder.patch_fields hp4
  have hun2 : st2.states[un.asUsize]? = some (Nfa.Thompson.Builder.State.union st.startPatterns) := by
    rw [hF _ hunlt]; exact hun
  obtain ⟨hZ1, hZ2, hZ3⟩ := Nfa.Thompson.Builder.reg_states (en := en) (cs := c.start) hun2 hM
  have hY : st4.states = Nfa.Thompson.Builder.patchAt (Nfa.Thompson.Builder.patchAt st2.states un c.start) c.end en := by
    rw [hs4, hs3]
  rw [← hY] at hZ1 hZ2 hZ3
  have hsz4 : st4.states.size = st2.states.size := by rw [hZ1]
  have hsp4 : st4.startPatterns = st.startPatterns.push c.start := by rw [hqa4, hqa3, hSP]
  refine ⟨by rw [hr4, hr3, hV, hrev], by rw [hpa4, hpa3, hPI], by rw [hsp4]; simp [hcnt], hnun, by omega, hnen,
    by omega, hne, by rw [hZ2, hsp4], ?_, by omega, ?_⟩
  · rw [hZ3 _ (Ne.symm hne), hF _ henlt]; exact hen
  · intro u stu h1 h2 h3 h4 m hm
    by_cases hu : u = un.asUsize
    · subst hu
      rw [hZ2] at h4
      cases h4
      simp only [Nfa.Thompson.Builder.State.succs, Array.toList_push, List.mem_append] at hm
      rcases hm with hm | hm
      · have := hcl un.asUsize (Nfa.Thompson.Builder.State.union st.startPatterns) hnun hunlt hne hun m hm
        exact ⟨this.1, by omega, this.2.2⟩
      · have := List.mem_singleton.1 hm
        subst this
        exact ⟨by omega, by omega, by omega⟩
    · by_cases hlt : u < st.states.size
      · rw [hZ3 u hu, hF u hlt] at h4
        have := hcl u stu h1 hlt h3 h4 m hm
        exact ⟨this.1, by omega, this.2.2⟩
      · rw [hZ3 u hu] at h4
        have := hC u stu (by omega) (by omega) h4 m hm
        exact ⟨by omega, by omega, by omega⟩

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

/-- What `cAltIter` leaves, from a builder `s` with no pattern and no start pattern: its start is in the range of the states it
pushed; with `E` the alternation's end `en` (more than one member) or nothing, the states of the range other than `E` have their
edges in the range and not in `E`; and the start is a `fail` state (no member), or the one member's start (one: the start
patterns are `#[start]`), or the union of the start patterns (more). (`cAltIter_acceptingS`'s proof, with the final
`AltExtra` and the union's alternates kept.) -/
theorem cAltIter_fin (it : Array (BuilderM ThompsonRef)) {s s' : Nfa.Thompson.Builder} {r : ThompsonRef}
    (hrev : s.reverse = false) (hpat : s.patternId = none) (hsp : s.startPatterns = #[])
    (hit : AltHit s it) (h : Compiler.cAltIter it s = .ok (r, s')) :
    ∃ E : Nat → Prop,
      s.states.size ≤ r.start.asUsize ∧ r.start.asUsize < s'.states.size ∧ ¬ E r.start.asUsize ∧
      (∀ k, E k → s.states.size ≤ k ∧ k < s'.states.size ∧
        s'.states[k]? = some (Nfa.Thompson.Builder.State.empty .ZERO)) ∧
      (∀ (k : Nat) (st : Nfa.Thompson.Builder.State), s.states.size ≤ k → k < s'.states.size → ¬ E k →
        s'.states[k]? = some st → ∀ n ∈ st.succs, s.states.size ≤ n.asUsize ∧ n.asUsize < s'.states.size ∧
          ¬ E n.asUsize) ∧
      ((it.size = 0 ∧ s'.states[r.start.asUsize]? = some Nfa.Thompson.Builder.State.fail) ∨
        (it.size = 1 ∧ s'.startPatterns = #[r.start]) ∨
        (2 ≤ it.size ∧ s'.states[r.start.asUsize]? = some (Nfa.Thompson.Builder.State.union s'.startPatterns))) := by
  have hsp0 : s.startPatterns.size = 0 := by rw [hsp]; rfl
  unfold Compiler.cAltIter at h
  rcases h0 : it[0]? with _ | m0
  · rw [h0] at h
    simp only at h
    have hsz0 : it.size = 0 := by
      have := Array.getElem?_eq_none_iff.1 h0
      omega
    unfold Compiler.cFail at h
    rw [Compiler.bind_ok] at h
    obtain ⟨id, s1, h1, h2⟩ := h
    rw [Compiler.pure_ok] at h2
    obtain ⟨hr, hs'⟩ := h2
    subst hr; subst hs'
    rw [Nfa.Thompson.Builder.addFail_eq] at h1
    obtain ⟨hst, hid, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h1
    have hsz : s'.states.size = s.states.size + 1 := by simp [hst]
    have hget : s'.states[id.asUsize]? = some Nfa.Thompson.Builder.State.fail := by simp [hst, hid]
    refine ⟨fun _ => False, by show _ ≤ id.asUsize; omega, by show id.asUsize < _; omega, fun h => h,
      fun k hk => hk.elim, ?_, Or.inl ⟨hsz0, hget⟩⟩
    intro k st h1 h2 _ hst' n hn
    have hk : k = id.asUsize := by omega
    subst hk
    rw [hget] at hst'
    cases hst'
    simp [Nfa.Thompson.Builder.State.succs] at hn
  · rw [h0] at h
    simp only at h
    rw [Compiler.bind_ok] at h
    obtain ⟨first, s1, hf, h⟩ := h
    have hi0 : 0 < it.size := (Array.getElem?_eq_some_iff.1 h0).1
    obtain ⟨A0, M0, G0, F0, V0, C0, PI0, SP0⟩ := hit 0 m0 s s1 first h0 hrev hpat (by simp) hf
    have hrev1 : s1.reverse = false := by rw [V0]; exact hrev
    rcases h1 : it[1]? with _ | m1
    · rw [h1] at h
      simp only at h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hsz1 : it.size = 1 := by
        have := Array.getElem?_eq_none_iff.1 h1
        omega
      refine ⟨fun _ => False, A0.1, A0.2, fun h => h, fun k hk => hk.elim, ?_,
        Or.inr (Or.inl ⟨hsz1, by rw [SP0, hsp]; rfl⟩)⟩
      intro k st h1 h2 _ hst' n hn
      exact ⟨(C0 k st h1 h2 hst' n hn).1, (C0 k st h1 h2 hst' n hn).2, fun h => h⟩
    · rw [h1] at h
      simp only at h
      rw [Compiler.bind_ok] at h
      obtain ⟨second, s2, hs2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨un, s3, hu, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨en, s4, he, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s5, hp1, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s6, hp2, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s7, hp3, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s8, hp4, h⟩ := h
      rw [Compiler.bind_ok] at h
      obtain ⟨_, s9, hloop, h⟩ := h
      rw [Compiler.pure_ok] at h
      obtain ⟨hr, hs'⟩ := h
      subst hr; subst hs'
      have hi1 : 1 < it.size := (Array.getElem?_eq_some_iff.1 h1).1
      obtain ⟨A1, M1, G1, F1, V1, C1, PI1, SP1⟩ := hit 1 m1 s1 s2 second h1 hrev1 PI0
        (by rw [SP0, hsp]; simp) hs2
      rw [Nfa.Thompson.Builder.addUnion_eq] at hu
      obtain ⟨hst3, hid3, hrev3, -⟩ := Nfa.Thompson.Builder.addSpec_ok hu
      rw [Nfa.Thompson.Builder.addEmpty_eq] at he
      obtain ⟨hst4, hid4, hrev4, -⟩ := Nfa.Thompson.Builder.addSpec_ok he
      obtain ⟨hs5, hr5, -⟩ := Nfa.Thompson.Builder.patch_meta hp1
      obtain ⟨hs6, hr6, -⟩ := Nfa.Thompson.Builder.patch_meta hp2
      obtain ⟨hs7, hr7, -⟩ := Nfa.Thompson.Builder.patch_meta hp3
      obtain ⟨hs8, hr8, -⟩ := Nfa.Thompson.Builder.patch_meta hp4
      obtain ⟨pid0, hM0⟩ := M0
      obtain ⟨pid1, hM1⟩ := M1
      have hsz3 : s3.states.size = s2.states.size + 1 := by simp [hst3]
      have hsz4 : s4.states.size = s2.states.size + 2 := by simp [hst4, hsz3]
      have hZu : s4.states[un.asUsize]? = some (Nfa.Thompson.Builder.State.union #[]) := by
        rw [hid3]
        simp [hst4, hst3, Array.getElem?_push]
      have hZe : s4.states[en.asUsize]? = some (Nfa.Thompson.Builder.State.empty .ZERO) := by
        rw [hid4, hst4, Array.getElem?_push_size]
      have hag4 : ∀ i, i < s2.states.size → s4.states[i]? = s2.states[i]? := by
        intro i hi
        simp [hst4, hst3, Array.getElem?_push, show i ≠ s2.states.size by omega]
        intro h; omega
      have hag41 : ∀ i, i < s1.states.size → s4.states[i]? = s1.states[i]? :=
        fun i hi => (hag4 i (by omega)).trans (F1 i hi)
      have hfe : first.end.asUsize < s1.states.size := (Array.getElem?_eq_some_iff.1 hM0).1
      have hse : second.end.asUsize < s2.states.size := (Array.getElem?_eq_some_iff.1 hM1).1
      have hM0' : s4.states[first.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid0) := by
        rw [hag41 _ hfe]; exact hM0
      have hM1' : s4.states[second.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid1) := by
        rw [hag4 _ hse]; exact hM1
      have hunv : un.asUsize = s2.states.size := hid3
      have henv : en.asUsize = s2.states.size + 1 := by rw [hid4, hsz3]
      have hS6 : s6.states = Nfa.Thompson.Builder.patchAt
          (Nfa.Thompson.Builder.patchAt s4.states un first.start) first.end en := by
        rw [hs6, hs5]
      obtain ⟨Z1, Z2, Z3⟩ := Nfa.Thompson.Builder.reg_states (en := en) (cs := first.start) hZu hM0'
      rw [← hS6] at Z1 Z2 Z3
      have hM1'' : s6.states[second.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid1) := by
        rw [Z3 _ (by omega)]; exact hM1'
      have hS8 : s8.states = Nfa.Thompson.Builder.patchAt
          (Nfa.Thompson.Builder.patchAt s6.states un second.start) second.end en := by
        rw [hs8, hs7]
      obtain ⟨Y1, Y2, Y3⟩ := Nfa.Thompson.Builder.reg_states (en := en) (cs := second.start) Z2 hM1''
      rw [← hS8] at Y1 Y2 Y3
      have hsz8 : s8.states.size = s2.states.size + 2 := by rw [Y1, Z1, hsz4]
      have hag8 : ∀ i, i ≠ un.asUsize → i < s2.states.size → s8.states[i]? = s2.states[i]? :=
        fun i hi1 hi2 => by rw [Y3 i hi1, Z3 i hi1, hag4 i hi2]
      have hsm0 := A0
      have hsm1 := A1
      have hbase : AltFin s.states.size un en 2 s8 := by
        obtain ⟨hp3a, hq3a, -⟩ := Nfa.Thompson.Builder.addSpec_pre0 (st := .union #[]) (fun pid => by simp) s2 un s3 hu
        obtain ⟨hp4a, hq4a, -⟩ := Nfa.Thompson.Builder.addSpec_pre0 (st := .empty .ZERO) (fun pid => by simp) s3 en s4 he
        obtain ⟨hp5a, hq5a⟩ := Nfa.Thompson.Builder.patch_fields hp1
        obtain ⟨hp6a, hq6a⟩ := Nfa.Thompson.Builder.patch_fields hp2
        obtain ⟨hp7a, hq7a⟩ := Nfa.Thompson.Builder.patch_fields hp3
        obtain ⟨hp8a, hq8a⟩ := Nfa.Thompson.Builder.patch_fields hp4
        have hsp8 : s8.startPatterns = ((#[] : Array StateID).push first.start).push second.start := by
          rw [hq8a, hq7a, hq6a, hq5a, hq4a, hq3a, SP1, SP0, hsp]
        refine ⟨by rw [hr8, hr7, hr6, hr5, hrev4, hrev3, V1]; exact hrev1,
          by rw [hp8a, hp7a, hp6a, hp5a, hp4a, hp3a, PI1], by rw [hsp8]; rfl, by omega, by omega, by omega,
          by omega, by omega, ?_, ?_, by omega, ?_⟩
        · rw [hsp8]; exact Y2
        · rw [Y3 _ (by omega), Z3 _ (by omega)]
          exact hZe
        · intro u stu h1 h2 h3 h4 n hn
          by_cases hu : u = un.asUsize
          · subst hu
            rw [Y2] at h4
            cases h4
            simp only [Nfa.Thompson.Builder.State.succs, Array.toList_push, List.nil_append,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl
            · exact ⟨A0.1, by omega, by omega⟩
            · exact ⟨by omega, by omega, by omega⟩
          · have hlt : u < s2.states.size := by omega
            rw [hag8 u hu hlt] at h4
            by_cases hl1 : u < s1.states.size
            · rw [F1 u hl1] at h4
              have := C0 u stu h1 hl1 h4 n hn
              exact ⟨by omega, by omega, by omega⟩
            · have := C1 u stu (by omega) hlt h4 n hn
              exact ⟨by omega, by omega, by omega⟩
      have hit2 : 2 ≤ it.size := by omega
      rw [Subarray.forIn_eq_forIn_toList, Compiler.toSubarray_two it hit2] at hloop
      have hfin := Nfa.Thompson.Builder.forIn_list_ok
        (fun (m : BuilderM ThompsonRef) (_ : PUnit) => (do
          let compiled ← m
          Nfa.Thompson.Builder.patch un compiled.start
          Nfa.Thompson.Builder.patch compiled.end en
          pure (ForInStep.yield PUnit.unit) : BuilderM (ForInStep PUnit)))
        (fun i _ st => AltFin s.states.size un en (2 + i) st) (it.toList.drop 2) ?_
        (it.toList.drop 2) 0 PUnit.unit s8 _ s'
        (fun j => by simp) (by simpa using hbase) hloop
      · obtain ⟨-, -, -, hnun, hunlt, hnen, henlt, hne, hun, hen, hng, hcl⟩ := hfin
        refine ⟨fun k => k = en.asUsize, hnun, hunlt, hne, fun k hk => ?_, fun k st h1 h2 h3 h4 n hn => ?_,
          Or.inr (Or.inr ⟨hit2, hun⟩)⟩
        · subst hk; exact ⟨hnen, henlt, hen⟩
        · exact hcl k st h1 h2 h3 h4 n hn
      · intro i m b st hmem hP r st' hf
        have hmem' : it[2 + i]? = some m := by
          rw [List.getElem?_drop] at hmem
          simpa using hmem
        rw [Compiler.bind_ok] at hf
        obtain ⟨c, st2, hc, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st3, hq1, hf⟩ := hf
        rw [Compiler.bind_ok] at hf
        obtain ⟨_, st4, hq2, hf⟩ := hf
        rw [Compiler.pure_ok] at hf
        obtain ⟨hr, hst'⟩ := hf
        subst hst'
        obtain ⟨A, M, G, F, V, C, PIc, SPc⟩ := hit (2 + i) m st st2 c hmem' hP.1 hP.2.1
          (by rw [hP.2.2.1, hsp0]; omega) hc
        obtain ⟨pid, hMp⟩ := M
        exact ⟨PUnit.unit, hr, AltFin.step hP A hMp G F V C PIc SPc hq1 hq2⟩

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

/-- The anchored prefix `cEmpty` pushes one state. -/
theorem cEmpty_size {s0 s1 : Nfa.Thompson.Builder} {pr : ThompsonRef} (h : Compiler.cEmpty s0 = .ok (pr, s1)) :
    s1.states.size = s0.states.size + 1 := by
  unfold Compiler.cEmpty at h
  rw [Compiler.bind_ok] at h
  obtain ⟨id, s1', h1, h2⟩ := h
  rw [Compiler.pure_ok] at h2
  obtain ⟨-, hs'⟩ := h2
  subst hs'
  rw [Nfa.Thompson.Builder.addEmpty_eq] at h1
  obtain ⟨hst, -, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h1
  simp [hst]

/-- The unanchored prefix `cAtLeast (dot anyByte) false 0` pushes three states (`compileStarts_prefixStates`'s count). -/
theorem unanchoredPrefix_size (comp : Compiler) {s0 s1 : Nfa.Thompson.Builder} {pr : ThompsonRef}
    (hpr : comp.cAtLeast (RegexSyntax.Hir.dot .anyByte) false 0 s0 = .ok (pr, s1)) :
    s1.states.size = s0.states.size + 3 := by
  obtain ⟨cls, hcls, p, hdot⟩ := Compiler.dot_anyByte
  unfold Compiler.cAtLeast at hpr
  simp only [beq_self_eq_true, ite_true] at hpr
  have hmin : Option.any (fun x => decide (x > 0)) (RegexSyntax.Hir.dot .anyByte).properties.minimumLen = true := by decide
  simp only [hmin, ite_true, Bool.false_eq_true, ite_false] at hpr
  rw [Compiler.bind_ok] at hpr
  obtain ⟨un, t1, h1, hpr⟩ := hpr
  rw [Compiler.bind_ok] at hpr
  obtain ⟨cr, t2, h2, hpr⟩ := hpr
  rw [Compiler.bind_ok] at hpr
  obtain ⟨_, t3, hp1, hpr⟩ := hpr
  rw [Compiler.bind_ok] at hpr
  obtain ⟨_, t4, hp2, hpr⟩ := hpr
  rw [Compiler.pure_ok] at hpr
  obtain ⟨hr, hs'⟩ := hpr
  subst hr; subst hs'
  rw [Nfa.Thompson.Builder.addUnionReverse_eq] at h1
  obtain ⟨hU, -, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h1
  rw [hdot, Compiler.c.eq_3] at h2
  unfold Compiler.cByteClass at h2
  rw [Compiler.bind_ok] at h2
  obtain ⟨en, t5, h5, h2⟩ := h2
  rw [Compiler.bind_ok] at h2
  obtain ⟨sp, t6, h6, h2⟩ := h2
  rw [Compiler.pure_ok] at h2
  obtain ⟨-, ht2⟩ := h2
  subst ht2
  rw [Nfa.Thompson.Builder.addEmpty_eq] at h5
  obtain ⟨hE, -, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h5
  rw [Nfa.Thompson.Builder.addSparse_eq] at h6
  obtain ⟨hS, -, -, -⟩ := Nfa.Thompson.Builder.addSpec_ok h6
  obtain ⟨hs3, -, -⟩ := Nfa.Thompson.Builder.patch_meta hp1
  obtain ⟨hs4, -, -⟩ := Nfa.Thompson.Builder.patch_meta hp2
  simp [hs4, hs3, hS, hE, hU, Nfa.Thompson.Builder.patchAt_size]

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

theorem compileStarts_alt (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    ∃ (n0 : Nat) (E : Nat → Prop),
      (n0 = 1 ∨ n0 = 3) ∧
      (n0 = 3 ↔ ∃ x y : StateID, b.states[u.asUsize]? = some (Nfa.Thompson.Builder.State.unionReverse #[x, y])) ∧
      n0 ≤ a.asUsize ∧ a.asUsize < b.states.size ∧ ¬ E a.asUsize ∧
      (∀ k, E k → n0 ≤ k ∧ k < b.states.size ∧ b.states[k]? = some (Nfa.Thompson.Builder.State.empty .ZERO)) ∧
      (∀ (k : Nat) (st : Nfa.Thompson.Builder.State), n0 ≤ k → k < b.states.size → ¬ E k → b.states[k]? = some st →
        ∀ n ∈ st.succs, n0 ≤ n.asUsize ∧ n.asUsize < b.states.size ∧ ¬ E n.asUsize) ∧
      ((exprs.size = 0 ∧ b.states[a.asUsize]? = some Nfa.Thompson.Builder.State.fail) ∨
        (exprs.size = 1 ∧ b.startPatterns = #[a]) ∨
        (2 ≤ exprs.size ∧ b.states[a.asUsize]? = some (Nfa.Thompson.Builder.State.union b.startPatterns))) := by
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, rfl, rfl⟩ :=
    compileStarts_decompAny comp exprs hrevc h
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, -, hpat1', hsp1', -, -, -, -, hPlast⟩ :=
    Compiler.prefix_bundle comp anch hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  obtain ⟨hNa1, hNa2, hF2⟩ := compileStarts_altFrame comp exprs hwf hrevc hrev1 hpat1 hsp1 hca
  obtain ⟨hbst, -, -⟩ := Nfa.Thompson.Builder.patch_meta hpatch
  obtain ⟨-, hbsp⟩ := Nfa.Thompson.Builder.patch_fields hpatch
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  have hb0' : b.states[0]? = (s1.states[0]?).map (Nfa.Thompson.Builder.patchState ca.start) := by
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifPos rfl, hF2 0 hN1]
  have hbsz : b.states.size = s2.states.size := by rw [hbst, Nfa.Thompson.Builder.patchAt_size]
  have hagr : ∀ k, k ≠ 0 → b.states[k]? = s2.states[k]? := by
    intro k hk
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifNeg (Ne.symm hk)]
  have hn0 : (s1.states.size = 1 ∨ s1.states.size = 3) ∧
      (s1.states.size = 3 ↔ ∃ x y : StateID,
        b.states[pr.start.asUsize]? = some (Nfa.Thompson.Builder.State.unionReverse #[x, y])) := by
    rw [hpr0, hb0']
    cases anch
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpr
      have hsz := unanchoredPrefix_size comp hpr
      rw [hs0s] at hsz
      obtain ⟨-, x, hx⟩ := hPlast.resolve_left (by simp)
      refine ⟨Or.inr (by simpa using hsz), ?_⟩
      rw [hx]
      simp only [Option.map_some, Nfa.Thompson.Builder.patchState]
      exact ⟨fun _ => ⟨x, ca.start, rfl⟩, fun _ => by simpa using hsz⟩
    · simp only [↓reduceIte] at hpr
      have hsz := cEmpty_size hpr
      rw [hs0s] at hsz
      obtain ⟨-, h0⟩ := hPlast.resolve_right (by simp)
      refine ⟨Or.inl (by simpa using hsz), ?_⟩
      rw [h0]
      simp only [Option.map_some, Nfa.Thompson.Builder.patchState]
      constructor
      · intro h3; simp at hsz; omega
      · rintro ⟨x, y, hxy⟩; cases hxy
  obtain ⟨E, hE1, hE2, hE3, hE4, hE5, hE6⟩ := cAltIter_fin (exprs.map comp.compilePattern) hrev1 hpat1 hsp1
    (altHit comp exprs hwf hrevc s1) hca
  have hsize : (exprs.map comp.compilePattern).size = exprs.size := by simp
  have hn1 : 1 ≤ s1.states.size := by omega
  refine ⟨s1.states.size, E, hn0.1, hn0.2, hE1, by rw [hbsz]; exact hE2, hE3, fun k hk => ?_,
    fun k st h1 h2 h3 h4 n hn => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hE4 k hk
    exact ⟨a1, by rw [hbsz]; exact a2, by rw [hagr k (by omega)]; exact a3⟩
  · rw [hbsz] at h2
    rw [hagr k (by omega)] at h4
    obtain ⟨a1, a2, a3⟩ := hE5 k st h1 h2 h3 h4 n hn
    exact ⟨a1, by rw [hbsz]; exact a2, a3⟩
  · have hne : ca.start.asUsize ≠ 0 := by omega
    rw [hagr _ hne, hbsp]
    rcases hE6 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨by rw [← hsize]; exact h0, h1⟩
    · exact Or.inr (Or.inl ⟨by rw [← hsize]; exact h0, h1⟩)
    · exact Or.inr (Or.inr ⟨by rw [← hsize]; exact h0, h1⟩)

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_alt

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17d2c: `compile_prefixShape` =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize

/-- A goto chain from a state inside the alternation's range, not `E`, stays there. -/
theorem gotoPath_alt {S : Array Nfa.Thompson.Builder.State} {n0 : Nat} {E : Nat → Prop}
    (hF : ∀ (k : Nat) (st : Nfa.Thompson.Builder.State), n0 ≤ k → k < S.size → ¬ E k → S[k]? = some st →
          ∀ n ∈ st.succs, n0 ≤ n.asUsize ∧ n.asUsize < S.size ∧ ¬ E n.asUsize)
    {x z : StateID} (hp : Nfa.Thompson.Builder.GotoPath S x z) (h1 : n0 ≤ x.asUsize) (h2 : x.asUsize < S.size)
    (h3 : ¬ E x.asUsize) : n0 ≤ z.asUsize ∧ z.asUsize < S.size ∧ ¬ E z.asUsize := by
  induction hp with
  | refl => exact ⟨h1, h2, h3⟩
  | step x y z h _ ih =>
    cases hx : S[x.asUsize]? with
    | none => rw [hx] at h; cases h
    | some st =>
      rw [hx] at h
      obtain ⟨a1, a2, a3⟩ := hF _ st h1 h2 h3 hx y (Nfa.Thompson.Builder.goto_mem_succs h)
      exact ih a1 a2 a3

/-- info: 'Leangrep.RegexAutomata.Hybrid.gotoPath_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gotoPath_alt

/-- Two `StateID`s with the same index are equal. -/
theorem stateID_ext_asUsize {p q : StateID} (h : p.asUsize = q.asUsize) : p = q := by
  obtain ⟨⟨v⟩⟩ := p
  obtain ⟨⟨w⟩⟩ := q
  have h' : v.toNat = w.toNat := h
  have : v = w := UInt32.toNat_inj.1 h'
  subst this; rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.stateID_ext_asUsize' does not depend on any axioms -/
#guard_msgs in
#print axioms stateID_ext_asUsize

theorem compile_prefixShape (comp : Compiler) (hirs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) : nfa.PrefixShape := by
  intro hne
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hb0 : ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  have hpre : comp.config.getUnanchoredPrefix = true := by
    cases hp : comp.config.getUnanchoredPrefix
    · exact absurd (build_noPrefix comp hirs hwf hrevc hp hb0 hcs nfa hbuild) hne
    · rfl
  obtain ⟨hcl, hge, -, ha, hu, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    Compiler.compileStarts_spec comp hirs hwf hrevc hpre hb0 hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  obtain ⟨rm, -, hSA, hSU, -, -, -, -, -, hgo, honto, hinj⟩ :=
    Nfa.Thompson.Builder.build_shape b a u nfa hbuild hcl hge hsz
  rcases hlast with ⟨hu0, -⟩ | ⟨⟨x, y, hxy⟩, -⟩
  · exfalso
    have hg := hgo u.asUsize _ hu0
    simp only [Nfa.Thompson.Builder.State.goto] at hg
    exact hne (by rw [hSA, hSU]; exact hg.symm)
  · obtain ⟨hu0, hya, hx2, h1, ⟨t, h2, ht0, ht255, ht1⟩, h3a⟩ :=
      compileStarts_prefixStates comp hirs hwf hrevc hb0 hcs x y hxy
    obtain ⟨n0, E, -, hn03, hn0a, ha', hEa, hE, hF, -⟩ := compileStarts_alt comp hirs hwf hrevc hb0 hcs
    -- state 0 is `u`
    have hu0' : u = StateID.ZERO := stateID_zero_of hu0
    have hxy' : b.states[0]? = some (Nfa.Thompson.Builder.State.unionReverse #[x, y]) := by
      rw [← hu0]; exact hxy
    have hmid : b.states[1]? = some (Nfa.Thompson.Builder.State.empty StateID.ZERO) := h1
    -- the NFA states of 0 and 2
    obtain ⟨s0', hs0lt, hs0, hc0⟩ := by
      have := hgo 0 _ hxy'
      simpa [Nfa.Thompson.Builder.State.goto] using this
    have hsu : nfa.state nfa.startUnanchored = .binaryUnion rm[a.asUsize]! rm[x.asUsize]! := by
      rw [hSU, hu0', show StateID.ZERO.asUsize = 0 from by decide]
      rw [Nfa.Thompson.Builder.nfa_state_eq hs0]
      rcases hc0 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · simp at h
      · rw [h]; simp [hya]
      · simp at h
    have h2x : b.states[x.asUsize]? = some (Nfa.Thompson.Builder.State.sparse #[t]) := by rw [hx2]; exact h2
    have hrm1 : rm[1]! = rm[0]! := by
      have := hgo 1 _ hmid
      simpa [Nfa.Thompson.Builder.State.goto, show StateID.ZERO.asUsize = 0 from by decide] using this
    have hsx : nfa.state rm[x.asUsize]! = .byteRange ⟨0, 255, nfa.startUnanchored⟩ := by
      obtain ⟨s2', hs2lt, hs2, hc2⟩ : ∃ st', (rm[x.asUsize]!).asUsize < nfa.states.size ∧
          nfa.states[(rm[x.asUsize]!).asUsize]? = some st' ∧
          (Nfa.Thompson.Builder.State.sparse #[t]).Corr rm st' := by
        have := hgo x.asUsize _ h2x
        simpa [Nfa.Thompson.Builder.State.goto] using this
      rw [Nfa.Thompson.Builder.nfa_state_eq hs2]
      rcases hc2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · simp at h
      · rw [h, hSU, hu0', show StateID.ZERO.asUsize = 0 from by decide, ← hrm1]
        obtain ⟨t0, t1, t2⟩ := t
        simp_all
      · simp at h
    have hn3 : n0 = 3 := hn03.2 ⟨x, y, hxy⟩
    have hsh : Nfa.Thompson.Builder.Shaped b.states nfa rm := by
      refine ⟨?_, ?_, honto⟩
      · intro sid n st hst hg
        have := hgo sid st hst
        rw [hg] at this
        exact this
      · intro sid st hst hg
        have := hgo sid st hst
        rw [hg] at this
        exact this
    have hs0k : (Nfa.Thompson.Builder.State.unionReverse #[x, y]).goto = none := by
      simp [Nfa.Thompson.Builder.State.goto]
    have hs2k : (Nfa.Thompson.Builder.State.sparse #[t]).goto = none := by
      simp [Nfa.Thompson.Builder.State.goto]
    -- every state of the alternation's range, not `en`, renumbers away from 0 and 2
    have hrng : ∀ w : StateID, 3 ≤ w.asUsize → w.asUsize < b.states.size → ¬ E w.asUsize →
        rm[w.asUsize]! ≠ rm[0]! ∧ rm[w.asUsize]! ≠ rm[x.asUsize]! := by
      intro w h1 h2 h3
      obtain ⟨z, hz, hzl, hzn⟩ := hge w h2
      obtain ⟨sz, hsz'⟩ : ∃ sz, b.states[z.asUsize]? = some sz := ⟨_, Array.getElem?_eq_getElem hzl⟩
      rw [hsz'] at hzn
      obtain ⟨c1, -, -⟩ := gotoPath_alt (n0 := n0) (E := E) hF hz (by omega) h2 h3
      have heq : rm[w.asUsize]! = rm[z.asUsize]! := hsh.gotoPath_eq hz
      rw [heq]
      constructor
      · intro hc
        have := hinj _ _ sz _ hsz' hxy' hzn hs0k hc
        omega
      · intro hc
        have := hinj _ _ sz _ hsz' h2x hzn hs2k hc
        omega
    have hps : nfa.prefixState = rm[x.asUsize]! := by simp [NFA.prefixState, hsu]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hps, hSA]; exact hsu
    · rw [hps]; exact hsx
    · rw [hps, hSA]; exact (hrng a (by omega) ha (hEa)).2
    · rw [hps, hSU, hu0', show StateID.ZERO.asUsize = 0 from by decide]
      intro hc
      have := hinj _ _ _ _ h2x hxy' hs2k hs0k hc
      omega
    · intro q hq hqu hqp n hn
      obtain ⟨sid, st, st', hst, hg, hrk, hnst', hc⟩ := honto q.asUsize hq
      rw [Nfa.Thompson.Builder.nfa_state_eq hnst'] at hn
      obtain ⟨n1, hn1, rfl⟩ := Nfa.Thompson.Builder.corr_succs hc n hn
      have hsidlt : sid < b.states.size := (Array.getElem?_eq_some_iff.1 hst).1
      have hs0' : sid ≠ 0 := by
        rintro rfl
        exact hqu (by rw [hSU, hu0', show StateID.ZERO.asUsize = 0 from by decide]; exact (stateID_ext_asUsize hrk).symm)
      have hs2' : sid ≠ x.asUsize := by
        rintro rfl
        exact hqp (by rw [hps]; exact (stateID_ext_asUsize hrk).symm)
      have hs1' : sid ≠ 1 := by
        rintro rfl
        rw [hmid] at hst
        cases hst
        simp [Nfa.Thompson.Builder.State.goto] at hg
      have hsE : ¬ E sid := by
        intro hE'
        obtain ⟨-, -, hes⟩ := hE sid hE'
        rw [hes] at hst
        cases hst
        simp [Nfa.Thompson.Builder.State.goto] at hg
      obtain ⟨c1, c2, c3⟩ := hF sid st (by omega) hsidlt hsE hst n1 hn1
      have := hrng n1 (by omega) c2 c3
      rw [hSU, hu0', show StateID.ZERO.asUsize = 0 from by decide, hps]
      exact ⟨this.1, this.2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_prefixShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_prefixShape

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17d2d: `compile_prefixLooks`: `build_intoNfa`, `intoNfa_prefixAny` =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexSyntax.Hir (LookSet)

/-- A union sets a look's bit when either side has it. -/
theorem contains_union (a b : LookSet) (l : RegexSyntax.Hir.Look) :
    (a.union b).contains l = (a.contains l || b.contains l) := by
  unfold LookSet.contains LookSet.union
  rw [u32_or_and_distrib]
  generalize a.bits &&& l.asRepr = x
  generalize b.bits &&& l.asRepr = y
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne, UInt32.or_eq_zero_iff]
  by_cases hx : x = 0 <;> simp [hx]

theorem pop_split {α : Type} (stk : Array α) (h : stk.size > 0) :
    stk.toList = stk.pop.toList ++ [stk[stk.size - 1]'(by omega)] := by
  have hne : stk.toList ≠ [] := by
    intro h0; have := Array.length_toList (xs := stk); simp [h0] at this; omega
  rw [Array.toList_pop]
  have h2 : stk.toList.getLast hne = stk[stk.size - 1] := by simp [List.getLast_eq_getElem]
  rw [← h2]; exact (List.dropLast_concat_getLast hne).symm

theorem mem_pop {α : Type} (stk : Array α) (y : α) (hy : y ∈ stk.pop.toList) : y ∈ stk.toList := by
  rw [Array.toList_pop] at hy
  exact List.dropLast_subset _ hy

theorem get_set! (seen : Array Bool) (t : Nat) (r : Nat) :
    (seen.set! t true)[r]! = if t = r ∧ t < seen.size then true else seen[r]! := by
  by_cases hr : r < seen.size
  · have hr' : r < (seen.set! t true).size := by simpa using hr
    rw [getElem!_pos (seen.set! t true) r hr', getElem!_pos seen r hr]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simpa using hr)]
    by_cases h1 : t = r
    · subst h1; simp [hr]
    · simp [h1]
  · have hr' : ¬ r < (seen.set! t true).size := by simpa using hr
    rw [getElem!_neg (seen.set! t true) r hr', getElem!_neg seen r hr]
    simp
    omega

/-- The state of `intoNfa`'s inner loop: `hasEmpty`, the stack, `seen` and `prefixAny`. -/
abbrev PfxSt := Bool × Array StateID × Array Bool × LookSet

/-- `intoNfa`'s inner `while` body, as Lean elaborates it. -/
def pfxBody (N : NFA) : Unit → PfxSt → Id (ForInStep PfxSt) := fun _ __s =>
  if _h : __s.snd.fst.size > 0 then
    if __s.snd.snd.fst[__s.snd.fst[__s.snd.fst.size - 1].asUsize]! = true then
      ForInStep.yield (__s.fst, __s.snd.fst.pop, __s.snd.snd.fst, __s.snd.snd.snd)
    else
      match N.states[__s.snd.fst[__s.snd.fst.size - 1].asUsize]! with
      | State.byteRange _ =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop, __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true,
            __s.snd.snd.snd)
      | State.sparse _ =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop, __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true,
            __s.snd.snd.snd)
      | State.fail =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop, __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true,
            __s.snd.snd.snd)
      | State.match _ =>
        ForInStep.yield
          (true, __s.snd.fst.pop, __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true,
            __s.snd.snd.snd)
      | State.look lk next =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop.push next,
            __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true,
            __s.snd.snd.snd.insert lk)
      | State.union alternates =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop ++ alternates,
            __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true, __s.snd.snd.snd)
      | State.binaryUnion alt1 alt2 =>
        ForInStep.yield
          (__s.fst, (__s.snd.fst.pop.push alt2).push alt1,
            __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true, __s.snd.snd.snd)
      | State.capture next _ _ _ =>
        ForInStep.yield
          (__s.fst, __s.snd.fst.pop.push next,
            __s.snd.snd.fst.set! __s.snd.fst[__s.snd.fst.size - 1].asUsize true, __s.snd.snd.snd)
  else ForInStep.done (__s.fst, __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd)

/-- The result of `intoNfa`'s inner loop from one start state. -/
def pfxRun (N : NFA) (he : Bool) (s : StateID) : PfxSt :=
  forIn (m := Id) Lean.Loop.mk (he, #[s], Array.replicate N.states.size false, LookSet.empty) (pfxBody N)

/-- `intoNfa`'s outer loop: `hasEmpty` and `lookSetPrefixAny`. -/
def pfxG (N : NFA) (__s : Bool × LookSet) (startId : StateID) : Bool × LookSet :=
  ((pfxRun N __s.1 startId).1, __s.2.union (pfxRun N __s.1 startId).2.2.2)

def pfxOuter (N : NFA) : Bool × LookSet :=
  N.startPatterns.toList.foldl (pfxG N) (N.hasEmpty, N.lookSetPrefixAny)

theorem intoNfa_eq (N : NFA) : N.intoNfa.lookSetPrefixAny = (pfxOuter N).2 := by
  simp only [NFA.intoNfa, Id.run, bind, pure]
  rw [← Array.forIn_toList]
  refine Eq.trans (congrArg Prod.snd (List.forIn_pure_yield_eq_foldl (m := Id) (l := N.startPatterns.toList)
    (fun (startId : StateID) (s : Bool × LookSet) =>
      ((pfxRun N s.1 startId).1, s.2.union (pfxRun N s.1 startId).2.2.2))
    (N.hasEmpty, N.lookSetPrefixAny))) ?_
  rfl

theorem state_congr (N : NFA) {a b : StateID} (h : a.asUsize = b.asUsize) : N.state a = N.state b := by
  unfold NFA.state; rw [h]

theorem epsStepL_congr (N : NFA) (lh : LookSet) {a b : StateID} (y : StateID) (h : a.asUsize = b.asUsize) :
    N.EpsStepL lh a y ↔ N.EpsStepL lh b y := by
  unfold NFA.EpsStepL; rw [state_congr N h]

/-- The invariant of `intoNfa`'s inner loop from the start state `s`: `seen` and the stack cover the closure of `s`,
every look of a `seen` look state is in `prefixAny`, and the stack holds states of the NFA. -/
structure PfxInv (N : NFA) (s : StateID) (b : PfxSt) : Prop where
  size : b.2.2.1.size = N.states.size
  rng : ∀ y ∈ b.2.1.toList, y.asUsize < N.states.size
  root : b.2.2.1[s.asUsize]! = true ∨ s ∈ b.2.1.toList
  closed : ∀ r : StateID, b.2.2.1[r.asUsize]! = true → ∀ y, N.EpsStepL LookSet.full r y →
    b.2.2.1[y.asUsize]! = true ∨ y ∈ b.2.1.toList
  looks : ∀ r : StateID, b.2.2.1[r.asUsize]! = true → ∀ l n, N.state r = .look l n →
    b.2.2.2.contains l = true

/-- The loop's measure: the unseen states, each worth `M + 1` (`M` bounds how many states one step pushes), plus the
stack. -/
def pfxMu (M : Nat) (b : PfxSt) : Nat := (b.2.2.1.toList.count false) * (M + 1) + b.2.1.size

theorem pfx_mark (N : NFA) (s : StateID) (M : Nat) (he he' : Bool) (stk stk' : Array StateID) (seen : Array Bool)
    (pa pa' : LookSet) (t : StateID) (L : List StateID)
    (hI : PfxInv N s (he, stk, seen, pa))
    (ht : stk.toList = stk.pop.toList ++ [t]) (hun : seen[t.asUsize]! ≠ true)
    (hst : stk'.toList = stk.pop.toList ++ L) (hL : ∀ y ∈ L, y.asUsize < N.states.size) (hLM : L.length ≤ M)
    (hstep : ∀ y, N.EpsStepL LookSet.full t y → y ∈ L)
    (hpa : ∀ l, pa.contains l = true → pa'.contains l = true)
    (hlook : ∀ l n, N.state t = .look l n → pa'.contains l = true) :
    PfxInv N s (he', stk', seen.set! t.asUsize true, pa') ∧
      pfxMu M (he', stk', seen.set! t.asUsize true, pa') < pfxMu M (he, stk, seen, pa) := by
  have htm : t ∈ stk.toList := by rw [ht]; simp
  have htl : t.asUsize < N.states.size := hI.rng t htm
  have hsz : seen.size = N.states.size := hI.size
  have hts : t.asUsize < seen.size := by omega
  have hget : ∀ r : StateID, (seen.set! t.asUsize true)[r.asUsize]! = true ↔
      (t.asUsize = r.asUsize ∨ seen[r.asUsize]! = true) := by
    intro r
    rw [get_set!]
    by_cases h : t.asUsize = r.asUsize
    · have hr : r.asUsize < seen.size := h ▸ hts
      simp [h, hr]
    · simp [h]
  have hmemold : ∀ y, y ∈ stk.toList → y ∈ stk'.toList ∨ y = t := by
    intro y hy
    rw [ht] at hy
    rcases List.mem_append.1 hy with h | h
    · left; rw [hst]; exact List.mem_append.2 (Or.inl h)
    · right; simpa using h
  have hLmem : ∀ y ∈ L, y ∈ stk'.toList := by
    intro y hy; rw [hst]; exact List.mem_append.2 (Or.inr hy)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (seen.set! t.asUsize true).size = _
    rw [Array.size_set!]; exact hsz
  · intro y hy
    have hy' : y ∈ stk'.toList := hy
    rw [hst] at hy'
    rcases List.mem_append.1 hy' with h | h
    · exact hI.rng y (mem_pop stk y h)
    · exact hL y h
  · show (seen.set! t.asUsize true)[s.asUsize]! = true ∨ s ∈ stk'.toList
    rcases hI.root with h | h
    · exact Or.inl ((hget s).2 (Or.inr h))
    · rcases hmemold s h with h | h
      · exact Or.inr h
      · exact Or.inl ((hget s).2 (Or.inl (by rw [h])))
  · intro r hr y hy
    have hr' := (hget r).1 hr
    show (seen.set! t.asUsize true)[y.asUsize]! = true ∨ y ∈ stk'.toList
    rcases hr' with h | h
    · exact Or.inr (hLmem y (hstep y ((epsStepL_congr N _ y h).2 hy)))
    · rcases hI.closed r h y hy with h1 | h1
      · exact Or.inl ((hget y).2 (Or.inr h1))
      · rcases hmemold y h1 with h2 | h2
        · exact Or.inr h2
        · exact Or.inl ((hget y).2 (Or.inl (by rw [h2])))
  · intro r hr l n hn
    rcases (hget r).1 hr with h | h
    · exact hlook l n (by rw [state_congr N h]; exact hn)
    · exact hpa l (hI.looks r h l n hn)
  · have hcnt : (seen.set! t.asUsize true).toList.count false + 1 = seen.toList.count false := by
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.count_set (by simpa using hts)]
      have hlt : seen.toList[t.asUsize]'(by simpa using hts) = false := by
        have h1 : seen[t.asUsize] ≠ true := by
          intro h1; apply hun; rw [getElem!_pos seen _ hts]; exact h1
        simpa using h1
      have hpos : 0 < seen.toList.count false :=
        List.count_pos_iff.2 (hlt ▸ List.getElem_mem (by simpa using hts))
      have hpos' : 0 < Array.count false seen := by simpa using hpos
      simp [hlt]
      omega
    have h1 : stk.size = stk.pop.size + 1 := by
      have := congrArg List.length ht
      simpa using this
    have h2 : stk'.size = stk.pop.size + L.length := by
      have := congrArg List.length hst
      simpa using this
    show (seen.set! t.asUsize true).toList.count false * (M + 1) + stk'.size <
      seen.toList.count false * (M + 1) + stk.size
    rw [← hcnt, Nat.succ_mul]
    omega

theorem pfx_step (N : NFA) (hwf : N.WF) (s : StateID) (M : Nat)
    (hM : ∀ r : StateID, r.asUsize < N.states.size → (N.state r).succs.length ≤ M)
    (b b' : PfxSt) (hI : PfxInv N s b) (h : pfxBody N () b = ForInStep.yield b') :
    PfxInv N s b' ∧ pfxMu M b' < pfxMu M b := by
  obtain ⟨he, stk, seen, pa⟩ := b
  unfold pfxBody at h
  simp only [] at h
  split at h
  · rename_i hpos
    have ht := pop_split stk hpos
    obtain ⟨t, ht'⟩ : ∃ t, t = stk[stk.size - 1]'(by omega) := ⟨_, rfl⟩
    rw [← ht'] at ht h
    have htm : t ∈ stk.toList := by rw [ht]; simp
    have htl : t.asUsize < N.states.size := hI.rng t htm
    have hsz : seen.size = N.states.size := hI.size
    split at h
    · rename_i hseen
      injection h with h
      subst h
      have hmemold : ∀ y, y ∈ stk.toList → y ∈ stk.pop.toList ∨ y = t := by
        intro y hy
        rw [ht] at hy
        rcases List.mem_append.1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa using h)
      have h1 : stk.size = stk.pop.size + 1 := by
        have := congrArg List.length ht
        simpa using this
      refine ⟨⟨hsz, ?_, ?_, ?_, hI.looks⟩, ?_⟩
      · intro y hy; exact hI.rng y (mem_pop stk y hy)
      · rcases hI.root with h | h
        · exact Or.inl h
        · rcases hmemold s h with h | h
          · exact Or.inr h
          · exact Or.inl (by rw [h]; exact hseen)
      · intro r hr y hy
        rcases hI.closed r hr y hy with h1 | h1
        · exact Or.inl h1
        · rcases hmemold y h1 with h2 | h2
          · exact Or.inr h2
          · exact Or.inl (by rw [h2]; exact hseen)
      · show seen.toList.count false * (M + 1) + stk.pop.size < seen.toList.count false * (M + 1) + stk.size
        omega
    · rename_i hseen
      have hun : seen[t.asUsize]! ≠ true := hseen
      have hsucc : ∀ y ∈ (N.state t).succs, y.asUsize < N.states.size := fun y hy => hwf.succs_lt t htl y hy
      have hMt := hM t htl
      split at h
      · rename_i trans heq
        injection h with h; subst h
        have hst : N.state t = State.byteRange trans := heq
        exact pfx_mark N s M he he stk stk.pop seen pa pa t [] hI ht hun (by simp) (by simp) (by simp)
          (fun y hy => by simp [NFA.EpsStepL, hst] at hy) (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i ts heq
        injection h with h; subst h
        have hst : N.state t = State.sparse ts := heq
        exact pfx_mark N s M he he stk stk.pop seen pa pa t [] hI ht hun (by simp) (by simp) (by simp)
          (fun y hy => by simp [NFA.EpsStepL, hst] at hy) (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i heq
        injection h with h; subst h
        have hst : N.state t = State.fail := heq
        exact pfx_mark N s M he he stk stk.pop seen pa pa t [] hI ht hun (by simp) (by simp) (by simp)
          (fun y hy => by simp [NFA.EpsStepL, hst] at hy) (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i pid heq
        injection h with h; subst h
        have hst : N.state t = State.match pid := heq
        exact pfx_mark N s M he true stk stk.pop seen pa pa t [] hI ht hun (by simp) (by simp) (by simp)
          (fun y hy => by simp [NFA.EpsStepL, hst] at hy) (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i lk next heq
        injection h with h; subst h
        have hst : N.state t = State.look lk next := heq
        rw [hst] at hsucc hMt
        simp only [State.succs] at hsucc hMt
        exact pfx_mark N s M he he stk (stk.pop.push next) seen pa (pa.insert lk) t [next] hI ht hun
          (by simp) (by simpa using hsucc next (by simp)) (by simpa using hMt)
          (fun y hy => by
            simp only [NFA.EpsStepL, hst] at hy
            simp [hy.2])
          (fun l h => contains_insert_mono _ _ _ h)
          (fun l n hn => by
            rw [hst] at hn
            injection hn with h1 h2
            subst h1
            exact contains_insert_self _ _)
      · rename_i alts heq
        injection h with h; subst h
        have hst : N.state t = State.union alts := heq
        rw [hst] at hsucc hMt
        simp only [State.succs] at hsucc hMt
        exact pfx_mark N s M he he stk (stk.pop ++ alts) seen pa pa t alts.toList hI ht hun
          (by simp) hsucc hMt
          (fun y hy => by
            simp only [NFA.EpsStepL, hst] at hy
            exact hy)
          (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i a1 a2 heq
        injection h with h; subst h
        have hst : N.state t = State.binaryUnion a1 a2 := heq
        rw [hst] at hsucc hMt
        simp only [State.succs] at hsucc hMt
        exact pfx_mark N s M he he stk ((stk.pop.push a2).push a1) seen pa pa t [a2, a1] hI ht hun
          (by simp) (by
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hsucc _ (by simp)
            · exact hsucc _ (by simp))
          (by simpa using hMt)
          (fun y hy => by
            simp only [NFA.EpsStepL, hst] at hy
            rcases hy with rfl | rfl <;> simp)
          (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
      · rename_i next pid g slot heq
        injection h with h; subst h
        have hst : N.state t = State.capture next pid g slot := heq
        rw [hst] at hsucc hMt
        simp only [State.succs] at hsucc hMt
        exact pfx_mark N s M he he stk (stk.pop.push next) seen pa pa t [next] hI ht hun
          (by simp) (by simpa using hsucc next (by simp)) (by simpa using hMt)
          (fun y hy => by
            simp only [NFA.EpsStepL, hst] at hy
            simp [hy])
          (fun l h => h)
          (fun l n hn => by rw [hst] at hn; cases hn)
  · cases h

theorem pfx_done (N : NFA) (s : StateID) (b b' : PfxSt) (hI : PfxInv N s b)
    (h : pfxBody N () b = ForInStep.done b') :
    ∀ q l n, N.EpsReachL LookSet.full (fun _ => False) s q → N.state q = .look l n →
      b'.2.2.2.contains l = true := by
  obtain ⟨he, stk, seen, pa⟩ := b
  unfold pfxBody at h
  simp only [] at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
  · rename_i hpos
    injection h with h
    subst h
    have hnil : stk.toList = [] := by
      have : stk.size = 0 := by omega
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    have hseen : ∀ x, seen[x.asUsize]! = true → ∀ q, N.EpsReachL LookSet.full (fun _ => False) x q →
        seen[q.asUsize]! = true := by
      intro x hx q hq
      induction hq with
      | refl a ha => exact hx
      | step a b c ha hst t ih =>
        rcases hI.closed a hx b hst with h1 | h1
        · exact ih h1
        · rw [hnil] at h1; cases h1
    intro q l n hq hn
    have hs : seen[s.asUsize]! = true := by
      rcases hI.root with h | h
      · exact h
      · rw [hnil] at h; cases h
    exact hI.looks q (hseen s hs q hq) l n hn

theorem exists_bound {α : Type} (l : List α) (f : α → Nat) : ∃ M, ∀ x ∈ l, f x ≤ M := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (f a) M, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hM x h) (Nat.le_max_right _ _)

theorem pfx_run (N : NFA) (hwf : N.WF) (he : Bool) (s : StateID) (hs : s.asUsize < N.states.size) :
    ∀ q l n, N.EpsReachL LookSet.full (fun _ => False) s q → N.state q = .look l n →
      (pfxRun N he s).2.2.2.contains l = true := by
  obtain ⟨M, hM⟩ := exists_bound N.states.toList (fun st => st.succs.length)
  have hM' : ∀ r : StateID, r.asUsize < N.states.size → (N.state r).succs.length ≤ M := by
    intro r hr
    apply hM
    unfold NFA.state
    rw [getElem!_pos N.states r.asUsize hr]
    exact Array.getElem_mem_toList _
  have hI0 : PfxInv N s (he, #[s], Array.replicate N.states.size false, LookSet.empty) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp at hy
      subst hy; exact hs
    · exact Or.inr (by simp)
    · intro r hr
      exfalso
      by_cases h : r.asUsize < N.states.size
      · rw [getElem!_pos _ _ (by simpa using h)] at hr
        simp at hr
      · rw [getElem!_neg _ _ (by simpa using h)] at hr
        simp at hr
    · intro r hr
      exfalso
      by_cases h : r.asUsize < N.states.size
      · rw [getElem!_pos _ _ (by simpa using h)] at hr
        simp at hr
      · rw [getElem!_neg _ _ (by simpa using h)] at hr
        simp at hr
  exact loopId_inv (pfxBody N) (PfxInv N s)
    (fun b' => ∀ q l n, N.EpsReachL LookSet.full (fun _ => False) s q → N.state q = .look l n →
      b'.2.2.2.contains l = true)
    (pfxMu M)
    (fun b b' hI h => pfx_step N hwf s M hM' b b' hI h)
    (fun b b' hI h => pfx_done N s b b' hI h)
    _ _ rfl hI0

theorem pfxFold_mono (N : NFA) (l : List StateID) (b : Bool × LookSet) (lk : RegexSyntax.Hir.Look)
    (h : b.2.contains lk = true) : (l.foldl (pfxG N) b).2.contains lk = true := by
  induction l generalizing b with
  | nil => exact h
  | cons a t ih =>
    apply ih
    show (b.2.union (pfxRun N b.1 a).2.2.2).contains lk = true
    rw [contains_union]
    simp [h]

theorem pfxFold_cover (N : NFA) (hwf : N.WF) (l : List StateID) (hl : ∀ x ∈ l, x.asUsize < N.states.size)
    (b : Bool × LookSet) (x : StateID) (hx : x ∈ l) :
    ∀ q lk n, N.EpsReachL LookSet.full (fun _ => False) x q → N.state q = .look lk n →
      (l.foldl (pfxG N) b).2.contains lk = true := by
  induction l generalizing b with
  | nil => cases hx
  | cons a t ih =>
    intro q lk n hq hn
    rcases List.mem_cons.1 hx with rfl | hxt
    · show (List.foldl (pfxG N) (pfxG N b x) t).2.contains lk = true
      apply pfxFold_mono
      show (b.2.union (pfxRun N b.1 x).2.2.2).contains lk = true
      rw [contains_union]
      simp [pfx_run N hwf b.1 x (hl x (by simp)) q lk n hq hn]
    · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ hxt q lk n hq hn

theorem intoNfa_fields (N : NFA) : N.intoNfa.states = N.states ∧ N.intoNfa.startAnchored = N.startAnchored ∧
    N.intoNfa.startUnanchored = N.startUnanchored ∧ N.intoNfa.startPatterns = N.startPatterns := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [NFA.intoNfa, Id.run, bind, pure]

theorem build_intoNfa (b : Nfa.Thompson.Builder) (a u : StateID) (nfa : NFA) (h : b.build a u = .ok nfa) :
    ∃ N : NFA, nfa = N.intoNfa ∧ N.states = nfa.states ∧ N.startAnchored = nfa.startAnchored ∧
      N.startUnanchored = nfa.startUnanchored ∧ N.startPatterns = nfa.startPatterns := by
  have key : ∃ N : NFA, nfa = N.intoNfa := by
    unfold Nfa.Thompson.Builder.build at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · exfalso
      split at h
      · cases h
      · rename_i v hv
        simp [panicWithPosWithDecl, panic, panicCore] at hv
    · split at h
      · rename_i n hn
        split at h
        · cases h
        · rename_i v hv
          split at h
          · cases h
          · rename_i v2 hv2
            injection h with h
            exact ⟨_, h.symm⟩
      · cases h
  obtain ⟨N, hN⟩ := key
  obtain ⟨h1, h2, h3, h4⟩ := intoNfa_fields N
  refine ⟨N, hN, ?_, ?_, ?_, ?_⟩ <;> rw [hN] <;> simp [*]

/-- info: 'Leangrep.RegexAutomata.Hybrid.build_intoNfa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms build_intoNfa

theorem intoNfa_prefixAny (N : NFA) (hwf : N.WF) (sid : StateID) (hsid : sid ∈ N.startPatterns.toList)
    (q : StateID) (l : RegexSyntax.Hir.Look) (n : StateID)
    (h : N.EpsReachL LookSet.full (fun _ => False) sid q) (hq : N.state q = .look l n) :
    N.intoNfa.lookSetPrefixAny.contains l = true := by
  rw [intoNfa_eq]
  exact pfxFold_cover N hwf N.startPatterns.toList (fun x hx => hwf.patterns_lt x hx)
    (N.hasEmpty, N.lookSetPrefixAny) sid hsid q l n h hq

/-- info: 'Leangrep.RegexAutomata.Hybrid.intoNfa_prefixAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intoNfa_prefixAny

theorem state_eq_of_states {N M : NFA} (h : N.states = M.states) (a : StateID) : N.state a = M.state a := by
  unfold NFA.state; rw [h]

theorem epsReachL_states {N M : NFA} (h : N.states = M.states) {lh : LookSet} {S : StateID → Prop}
    {a c : StateID} (hr : N.EpsReachL lh S a c) : M.EpsReachL lh S a c := by
  induction hr with
  | refl a ha => exact .refl a ha
  | step a b c ha hst t ih =>
    refine .step a b c ha ?_ ih
    unfold NFA.EpsStepL at hst ⊢
    rwa [← state_eq_of_states h]

theorem wf_of_fields {N M : NFA} (hM : M.WF) (h1 : N.states = M.states) (h2 : N.startAnchored = M.startAnchored)
    (h3 : N.startUnanchored = M.startUnanchored) (h4 : N.startPatterns = M.startPatterns) : N.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sid hsid n hn
    rw [state_eq_of_states h1] at hn
    rw [h1] at hsid ⊢
    exact hM.succs_lt sid hsid n hn
  · rw [h2, h1]; exact hM.anchored_lt
  · rw [h3, h1]; exact hM.unanchored_lt
  · intro sid hsid
    rw [h4] at hsid
    rw [h1]; exact hM.patterns_lt sid hsid
  · intro sid st hst
    rw [state_eq_of_states h1] at hst
    exact hM.sparse_sorted sid st hst

/-- From a state that is a start pattern, a failing state, or a union of start patterns, an epsilon chain that ends in a look
state passes through a start pattern. -/
theorem startReach (nfa : NFA) (sa : StateID)
    (hK : sa ∈ nfa.startPatterns.toList ∨ nfa.state sa = .fail ∨
      (∃ x y, nfa.state sa = .binaryUnion x y ∧ x ∈ nfa.startPatterns.toList ∧ y ∈ nfa.startPatterns.toList) ∨
      (∃ alts : Array StateID, nfa.state sa = .union alts ∧ ∀ z ∈ alts.toList, z ∈ nfa.startPatterns.toList))
    (q : StateID) (h : nfa.EpsReachL LookSet.full (fun _ => False) sa q) :
    (∃ sid ∈ nfa.startPatterns.toList, nfa.EpsReachL LookSet.full (fun _ => False) sid q) ∨
      ∀ l n, nfa.state q ≠ .look l n := by
  rcases hK with hK | hK | ⟨x, y, hxy, hx, hy⟩ | ⟨alts, halts, hz⟩
  · exact Or.inl ⟨sa, hK, h⟩
  · cases h with
    | refl _ _ => exact Or.inr (fun l n hn => by rw [hK] at hn; cases hn)
    | step _ b _ _ hst t => simp [NFA.EpsStepL, hK] at hst
  · cases h with
    | refl _ _ => exact Or.inr (fun l n hn => by rw [hxy] at hn; cases hn)
    | step _ b _ _ hst t =>
      simp only [NFA.EpsStepL, hxy] at hst
      rcases hst with rfl | rfl
      · exact Or.inl ⟨_, hx, t⟩
      · exact Or.inl ⟨_, hy, t⟩
  · cases h with
    | refl _ _ => exact Or.inr (fun l n hn => by rw [halts] at hn; cases hn)
    | step _ b _ _ hst t =>
      simp only [NFA.EpsStepL, halts] at hst
      exact Or.inl ⟨_, hz b hst, t⟩

theorem compile_prefixLooks (comp : Compiler) (hirs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) : nfa.PrefixLooks := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hb0 : ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hcl, hge, hss, ha, hu, -⟩ := compileStarts_closedAny comp hirs hwf hrevc hb0 hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  have hpn : b.startPatterns.size ≤ Leangrep.RegexAutomata.PatternID.LIMIT :=
    Compiler.compileStarts_patterns comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  obtain ⟨rm, -, hSA, -, hP, -, -, -, -, hgo, -, -⟩ :=
    Nfa.Thompson.Builder.build_shape b a u nfa hbuild hcl hge hsz
  obtain ⟨N, hN, h1, h2, h3, h4⟩ := build_intoNfa b a u nfa hbuild
  obtain ⟨-, -, -, -, -, -, -, -, -, hlast⟩ := compileStarts_alt comp hirs hwf hrevc hb0 hcs
  have hWF : (∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size) → nfa.WF := fun hsp =>
    (Nfa.Thompson.Builder.build_spec b a u nfa hbuild hcl hge hsz hpn hss ha hu hsp).1
  have hmemf : ∀ z ∈ b.startPatterns.toList, rm[z.asUsize]! ∈ nfa.startPatterns.toList := by
    intro z hz
    rw [hP, Array.toList_map]
    exact List.mem_map.2 ⟨z, hz, rfl⟩
  have finish : nfa.WF → (nfa.startAnchored ∈ nfa.startPatterns.toList ∨ nfa.state nfa.startAnchored = .fail ∨
      (∃ x y, nfa.state nfa.startAnchored = .binaryUnion x y ∧ x ∈ nfa.startPatterns.toList ∧
        y ∈ nfa.startPatterns.toList) ∨
      (∃ alts : Array StateID, nfa.state nfa.startAnchored = .union alts ∧
        ∀ z ∈ alts.toList, z ∈ nfa.startPatterns.toList)) →
      ∀ q l n, nfa.EpsReachL LookSet.full (fun _ => False) nfa.startAnchored q → nfa.state q = .look l n →
        nfa.lookSetPrefixAny.contains l = true := by
    intro hW hK q l n hq hn
    rcases startReach nfa nfa.startAnchored hK q hq with ⟨sid, hsid, hr⟩ | hno
    · have hWN : N.WF := wf_of_fields hW h1 h2 h3 h4
      have hrN := epsReachL_states h1.symm hr
      have hsidN : sid ∈ N.startPatterns.toList := by rw [h4]; exact hsid
      have := intoNfa_prefixAny N hWN sid hsidN q l n hrN ((state_eq_of_states h1 q).trans hn)
      rw [← hN] at this
      exact this
    · exact absurd hn (hno l n)
  have hA : ∀ q l n, nfa.EpsReachL LookSet.full (fun _ => False) nfa.startAnchored q → nfa.state q = .look l n →
      nfa.lookSetPrefixAny.contains l = true := by
    rcases hlast with ⟨-, hfa⟩ | ⟨-, hsp1⟩ | ⟨-, hun⟩
    · -- no pattern: the anchored start is a `fail` state
      have hg := hgo a.asUsize _ hfa
      simp only [Nfa.Thompson.Builder.State.goto] at hg
      obtain ⟨st', -, hs', hc⟩ := hg
      have hfail : nfa.state nfa.startAnchored = .fail := by
        rw [hSA, Nfa.Thompson.Builder.nfa_state_eq hs']
        simpa [Nfa.Thompson.Builder.State.Corr] using hc
      intro q l n hq hn
      cases hq with
      | refl _ _ => rw [hfail] at hn; cases hn
      | step _ b _ _ hst t => simp [NFA.EpsStepL, hfail] at hst
    · -- one pattern: the anchored start is its start
      have hsp : ∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size := by
        intro x hx
        rw [hsp1] at hx
        simp at hx
        subst hx; exact ha
      refine finish (hWF hsp) (Or.inl ?_)
      rw [hSA]
      exact hmemf a (by rw [hsp1]; simp)
    · -- two or more: the anchored start is the union of the pattern starts
      have hsp : ∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size := fun x hx =>
        hcl a.asUsize _ hun x hx
      refine finish (hWF hsp) ?_
      by_cases hs1 : b.startPatterns.size = 1
      · have := hgo a.asUsize _ hun
        rw [Nfa.Thompson.Builder.goto_union_one _ hs1] at this
        refine Or.inl ?_
        rw [hSA]
        simp only [] at this
        rw [this]
        exact hmemf _ (by simp)
      · have := hgo a.asUsize _ hun
        rw [Nfa.Thompson.Builder.goto_union_ne _ hs1] at this
        obtain ⟨st', -, hs', hc⟩ := this
        have hst : nfa.state nfa.startAnchored = st' := by
          rw [hSA, Nfa.Thompson.Builder.nfa_state_eq hs']
        simp only [Nfa.Thompson.Builder.State.Corr] at hc
        rcases hc with ⟨h0, hf⟩ | ⟨h2', hb⟩ | ⟨h3', hu'⟩
        · exact Or.inr (Or.inl (by rw [hst, hf]))
        · refine Or.inr (Or.inr (Or.inl ⟨_, _, by rw [hst, hb], ?_, ?_⟩))
          · apply hmemf
            have : b.startPatterns[0]! ∈ b.startPatterns.toList := by
              rw [getElem!_pos b.startPatterns 0 (by omega)]; exact Array.getElem_mem_toList _
            exact this
          · apply hmemf
            have : b.startPatterns[1]! ∈ b.startPatterns.toList := by
              rw [getElem!_pos b.startPatterns 1 (by omega)]; exact Array.getElem_mem_toList _
            exact this
        · refine Or.inr (Or.inr (Or.inr ⟨_, by rw [hst, hu'], ?_⟩))
          intro z hz
          rw [hP]
          exact hz
  intro q l n hq hn
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · rw [← hne] at hq
    exact hA q l n hq hn
  · obtain ⟨hsu, hsx, -, -, -⟩ := compile_prefixShape comp hirs hwf hrevc nfa hcomp hne
    have hnp : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hsx]; rfl
    rcases prefix_closure nfa _ _ _ _ _ _ hsu hnp hq with h | h | h
    · rw [h, hsu] at hn; cases hn
    · rw [h, hsx] at hn; cases hn
    · exact hA q l n h hn

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_prefixLooks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_prefixLooks

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17g2a: `Lazy.initCache_ok`, `Cache.new_ok` and `Cache.search_ok` (session 406)

A new cache (`Cache.new`, `initCache` on empty tables) is `Cache.Ok`: `initCache_explicit` (from P20.17g1's `initCache_eq` and
`initTail_run`) gives its explicit tables (`initT`: three rows of `unknownId`, each sentinel row overwritten on the classes
below `alphabetLen` by `setAllT_get`; `initMap`: the dead state mapped to the dead ID), and `initOk` checks the twelve
clauses of `Cache.Ok` on them (the padding entries stay `unknownId`: `pad`). The instances `LawfulBEq State` and
`LawfulHashable State` (`State`'s `BEq` and `Hashable` are those of `bytes.data`) are for the later pieces too.
`Cache.search_ok` is a transfer: `searchStart`, `searchUpdate` and `searchFinish` change only `bytesSearched` and
`progress`, which `Cache.Ok` and `Cache.StartTagged` do not read. No lean-regex file is followed. -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open LazyStateID

theorem dead_ok (nfa : NFA) : State.dead.Ok nfa := by
  refine ⟨StateBuilderEmpty.new.intoMatches.intoNfa, [], dead_closed.1, dead_closed.2, by simp, by simp, by simp, rfl, ?_⟩
  intro l
  have h := dead_lookNeed
  have h0 : State.dead.lookNeed.bits = 0 := by
    unfold Leangrep.RegexSyntax.Hir.LookSet.isEmpty at h; simpa using h
  constructor
  · intro hc; unfold Leangrep.RegexSyntax.Hir.LookSet.contains at hc; rw [h0] at hc; simp at hc
  · rintro ⟨x, hx, -⟩; simp at hx

theorem unknownId_untagged (dfa : DFA) : dfa.unknownId.asUsizeUntagged = 0 := by
  unfold DFA.unknownId
  rw [LazyStateID.untagged_toUnknown, LazyStateID.untagged_eq, LazyStateID.newUnchecked_val _ (by decide)]
theorem quitId_untagged (dfa : DFA) (hdfa : dfa.Wf) : dfa.quitId.asUsizeUntagged = 2 * dfa.stride := by
  have h4 := hdfa.facts.2.2.2.2.2
  have hM : LazyStateID.MAX < 2^27 := by decide
  unfold DFA.quitId
  rw [LazyStateID.untagged_toQuit, LazyStateID.untagged_eq]
  have e : (2 <<< dfa.stride2) = 2 * dfa.stride := by
    show _ = 2 * (1 <<< dfa.stride2); rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [e, LazyStateID.newUnchecked_val _ (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

-- plain n < 2^27 has no tag bit
theorem newUnchecked_tag (n : Nat) (h : n < 2^27) (k : Nat) (hk : 27 ≤ k) (_hk2 : k < 32) :
    (newUnchecked n).val.toNat.testBit k = false := by
  rw [LazyStateID.newUnchecked_val _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))

theorem sentinel_tags (dfa : DFA) (hdfa : dfa.Wf) :
    dfa.unknownId.isStart = false ∧ dfa.unknownId.isMatch = false ∧ dfa.unknownId.isDead = false ∧ dfa.unknownId.isQuit = false ∧
    dfa.deadId.isStart = false ∧ dfa.deadId.isMatch = false ∧ dfa.deadId.isQuit = false ∧
    dfa.quitId.isStart = false ∧ dfa.quitId.isMatch = false ∧ dfa.quitId.isDead = false ∧ dfa.quitId.isUnknown = false := by
  have h4 := hdfa.facts.2.2.2.2.2
  have hM : LazyStateID.MAX < 2^27 := by decide
  have e1 : (1 <<< dfa.stride2) = dfa.stride := rfl
  have e2 : (2 <<< dfa.stride2) = 2 * dfa.stride := by
    show _ = 2 * (1 <<< dfa.stride2); rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  unfold DFA.unknownId DFA.deadId DFA.quitId
  simp only [isStart_toUnknown, isMatch_toUnknown, isDead_toUnknown, isQuit_toUnknown, isStart_toDead, isMatch_toDead,
    isQuit_toDead, isStart_toQuit, isMatch_toQuit, isDead_toQuit, isUnknown_toQuit, e1, e2]
  simp only [isStart_eq, isMatch_eq, isDead_eq, isQuit_eq, isUnknown_eq]
  refine ⟨newUnchecked_tag _ (by decide) _ (by decide) (by decide), newUnchecked_tag _ (by decide) _ (by decide) (by decide),
    newUnchecked_tag _ (by decide) _ (by decide) (by decide), newUnchecked_tag _ (by decide) _ (by decide) (by decide),
    newUnchecked_tag _ (by omega) _ (by decide) (by decide), newUnchecked_tag _ (by omega) _ (by decide) (by decide),
    newUnchecked_tag _ (by omega) _ (by decide) (by decide), newUnchecked_tag _ (by omega) _ (by decide) (by decide),
    newUnchecked_tag _ (by omega) _ (by decide) (by decide), newUnchecked_tag _ (by omega) _ (by decide) (by decide),
    newUnchecked_tag _ (by omega) _ (by decide) (by decide)⟩

def initT (dfa : DFA) : Array LazyStateID :=
  setAllT dfa dfa.quitId dfa.quitId (setAllT dfa dfa.deadId dfa.deadId (setAllT dfa dfa.unknownId dfa.unknownId
    (((#[] ++ Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId)))

def initMap (dfa : DFA) : Std.HashMap State LazyStateID :=
  ((((({} : Std.HashMap State LazyStateID).insert State.dead dfa.unknownId).insert State.dead dfa.deadId).insert
    State.dead dfa.quitId).insert State.dead dfa.deadId)

theorem initT_size (dfa : DFA) : (initT dfa).size = 3 * dfa.stride := by
  unfold initT
  simp only [setAllT_size, Array.size_append, Array.size_replicate]
  simp; omega

theorem getElem!_append_r {α} [Inhabited α] (a b : Array α) (j : Nat) (h : a.size ≤ j) :
    (a ++ b)[j]! = b[j - a.size]! := by
  simp only [getElem!_def, Array.getElem?_append_right h]

theorem allU_append {α} [Inhabited α] (x : α) (a b : Array α) (ha : ∀ i, i < a.size → a[i]! = x)
    (hb : ∀ i, i < b.size → b[i]! = x) : ∀ i, i < (a ++ b).size → (a ++ b)[i]! = x := by
  intro i hi
  rw [Array.size_append] at hi
  by_cases h : i < a.size
  · rw [getElem!_append_l _ _ _ h]; exact ha i h
  · rw [getElem!_append_r _ _ _ (by omega)]; exact hb _ (by omega)

theorem initBase_get (dfa : DFA) (i : Nat) (hi : i < 3 * dfa.stride) :
    (((#[] ++ Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId)[i]! = dfa.unknownId := by
  have hr : ∀ i, i < (Array.replicate dfa.stride dfa.unknownId).size → (Array.replicate dfa.stride dfa.unknownId)[i]! = dfa.unknownId := by
    intro i hi; rw [Array.size_replicate] at hi; exact getElem!_replicate' _ _ _ hi
  have h0 : ∀ i, i < (#[] : Array LazyStateID).size → (#[] : Array LazyStateID)[i]! = dfa.unknownId := by
    intro i hi; simp at hi
  refine allU_append _ _ _ (allU_append _ _ _ (allU_append _ _ _ h0 hr) hr) hr i ?_
  simp only [Array.size_append, Array.size_replicate]; simp; omega

theorem initT_get (dfa : DFA) (hdfa : dfa.Wf) (j : Nat) (hj : j < 3 * dfa.stride) :
    (initT dfa)[j]! = if 2 * dfa.stride ≤ j ∧ j < 2 * dfa.stride + dfa.classes.alphabetLen then dfa.quitId
      else if dfa.stride ≤ j ∧ j < dfa.stride + dfa.classes.alphabetLen then dfa.deadId
      else if j < dfa.classes.alphabetLen then dfa.unknownId else dfa.unknownId := by
  have hbase : (((#[] ++ Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId).size = 3 * dfa.stride := by
    simp only [Array.size_append, Array.size_replicate]; simp; omega
  unfold initT
  have h1 := setAllT_size dfa dfa.unknownId dfa.unknownId (((#[] ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId)
  have h2 := setAllT_size dfa dfa.deadId dfa.deadId (setAllT dfa dfa.unknownId dfa.unknownId (((#[] ++ Array.replicate dfa.stride dfa.unknownId) ++
      Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId))
  rw [h1, hbase] at h2
  rw [setAllT_get dfa hdfa, setAllT_get dfa hdfa, setAllT_get dfa hdfa, h1, h2, hbase, quitId_untagged dfa hdfa, deadId_untagged dfa hdfa,
    unknownId_untagged dfa, initBase_get dfa j hj]
  by_cases a : 2 * dfa.stride ≤ j ∧ j < 2 * dfa.stride + dfa.classes.alphabetLen
  · rw [if_pos ⟨a.1, a.2, hj⟩, if_pos a]
  · by_cases b : dfa.stride ≤ j ∧ j < dfa.stride + dfa.classes.alphabetLen
    · rw [if_neg (fun h => a ⟨h.1, h.2.1⟩), if_pos ⟨b.1, b.2, hj⟩, if_neg a, if_pos b]
    · by_cases c : j < dfa.classes.alphabetLen
      · rw [if_neg (fun h => a ⟨h.1, h.2.1⟩), if_neg (fun h => b ⟨h.1, h.2.1⟩), if_neg a, if_neg b, if_pos ⟨by omega, by omega, hj⟩, if_pos c]
      · rw [if_neg (fun h => a ⟨h.1, h.2.1⟩), if_neg (fun h => b ⟨h.1, h.2.1⟩),
          if_neg (fun h => c (by have := h.2.1; omega)), if_neg a, if_neg b, if_neg c]

theorem state_ext' {a b : State} (h : a.bytes.data = b.bytes.data) : a = b := by
  cases a with | mk x => cases b with | mk y =>
  cases x with | mk xd => cases y with | mk yd => simp only at h; subst h; rfl

instance : LawfulBEq State where
  eq_of_beq {a b} h := state_ext' (eq_of_beq (show (a.bytes.data == b.bytes.data) = true from h))
  rfl {a} := show (a.bytes.data == a.bytes.data) = true from beq_self_eq_true a.bytes.data

instance : LawfulHashable State where
  hash_eq a b h := by rw [eq_of_beq h]

theorem initMap_dead (dfa : DFA) : (initMap dfa).get? State.dead = some dfa.deadId := by
  unfold initMap
  simp [Std.HashMap.get?_eq_getElem?]

theorem initMap_ne (dfa : DFA) (s : State) (h : s ≠ State.dead) : (initMap dfa).get? s = none := by
  unfold initMap
  have : ¬ (State.dead == s) = true := fun hh => h (eq_of_beq hh).symm
  simp [Std.HashMap.get?_eq_getElem?, this]

theorem initIdOk_dead (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (hS : c.states = #[State.dead, State.dead, State.dead]) :
    Cache.IdOk dfa c dfa.deadId ∧ dfa.getCachedState c dfa.deadId = State.dead := by
  have hst := deadId_untagged dfa hdfa
  have hpos : 0 < dfa.stride := by have := hdfa.facts.2.2.2.1; have := hdfa.facts.2.2.1; omega
  have h1 : dfa.stride / dfa.stride = 1 := Nat.div_self hpos
  have hget : dfa.getCachedState c dfa.deadId = State.dead := by
    unfold DFA.getCachedState
    have : dfa.deadId.asUsizeUntagged >>> dfa.stride2 = 1 := by
      rw [hst, Nat.shiftRight_eq_div_pow]
      have : dfa.stride = 2 ^ dfa.stride2 := by
        show 1 <<< dfa.stride2 = _; rw [Nat.shiftLeft_eq]; omega
      rw [← this]; exact h1
    rw [this, hS]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hget⟩
  · rw [hst]; exact Nat.mod_self _
  · rw [hst, h1, hS]; decide
  · rw [hget, (sentinel_tags dfa hdfa).2.2.2.2.2.1, dead_isMatch]
  · intro h; rw [deadId_unknown dfa hdfa] at h; cases h
  · intro _; rfl
  · intro h; rw [(sentinel_tags dfa hdfa).2.2.2.2.2.2.1] at h; cases h
  · intro _; right; left; exact isDead_toDead _

theorem initT_mem (dfa : DFA) (hdfa : dfa.Wf) (j : LazyStateID) (hj : j ∈ (initT dfa).toList) :
    j = dfa.unknownId ∨ j = dfa.deadId ∨ j = dfa.quitId := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hi' : i < 3 * dfa.stride := by rw [← initT_size]; simpa using hi
  have : (initT dfa).toList[i] = (initT dfa)[i]! := by
    rw [getElem!_pos (initT dfa) i (by simpa using hi)]; simp
  rw [this, initT_get dfa hdfa i hi']
  split
  · right; right; rfl
  · split
    · right; left; rfl
    · left; split <;> rfl

theorem initOk (dfa : DFA) (hdfa : dfa.Wf) (c' : Cache) (hT : c'.trans = initT dfa)
    (hS : c'.states = #[State.dead, State.dead, State.dead]) (hst : c'.starts = Array.replicate (startsLen dfa) dfa.unknownId)
    (hM : c'.statesToId = initMap dfa)
    (hsp : c'.sparses.set1.Wf dfa.nfa.states.size ∧ c'.sparses.set2.Wf dfa.nfa.states.size)
    (hsv : ∀ id st, c'.stateSaver = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead) : Cache.Ok dfa c' := by
  obtain ⟨hcov, hbd, hα, h2, h257, h4⟩ := hdfa.facts
  have hS3 : c'.states.size = 3 := by rw [hS]; rfl
  have hSget : ∀ i, i < 3 → c'.states[i]! = State.dead := by
    intro i hi; rw [hS]; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have hid := initIdOk_dead dfa hdfa c' hS
  have hpos : 0 < dfa.stride := by omega
  refine ⟨⟨?_, ?_, hα, ?_⟩, ⟨hSget 0 (by omega), hSget 1 (by omega), hSget 2 (by omega), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hsp, hsv, ?_, ?_⟩
  · rw [hT, initT_size, hS3]
  · omega
  · rw [hst]; simp [startsLen]
  · intro cls hcls
    have e1 := initT_get dfa hdfa cls (by omega)
    have e2 := initT_get dfa hdfa (dfa.stride + cls) (by omega)
    have e3 := initT_get dfa hdfa (2 * dfa.stride + cls) (by omega)
    rw [hT]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, if_neg (by omega), if_neg (by omega), if_pos hcls]
    · rw [e2, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    · rw [e3, if_pos ⟨by omega, by omega⟩]
  · intro i hi
    rw [hS3] at hi
    rw [hSget i hi]; exact dead_ok _
  · intro s j hj
    rw [hM] at hj
    by_cases h : s = State.dead
    · subst h
      rw [initMap_dead] at hj
      cases hj
      exact hid
    · rw [initMap_ne dfa s h] at hj; cases hj
  · rw [hM]; exact initMap_dead dfa
  · intro i hi hi3; rw [hS3] at hi3; omega
  · intro i hi hi3; rw [hS3] at hi3; omega
  · have hmem : ∀ j ∈ c'.starts.toList, j = dfa.unknownId := by
      intro j hj; rw [hst] at hj; simp at hj; exact hj.2
    have hl : Start.len = 6 := rfl
    have hsz : 12 ≤ startsLen dfa := by unfold startsLen; rw [hl]; split <;> omega
    refine ⟨fun j hj => Or.inl (hmem j hj), ?_, ?_⟩
    · intro i st hi _
      left
      rw [hst, getElem!_replicate' _ _ _ (by omega)]
    · intro i st hi _
      left
      rw [hst, getElem!_replicate' _ _ _ (by omega)]
  · intro i hi hi3; rw [hS3] at hi3; omega
  · intro i hi cls h1 h2
    rw [hS3] at hi
    have hlt : i * dfa.stride + cls < 3 * dfa.stride := by
      have : i * dfa.stride ≤ 2 * dfa.stride := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hT, initT_get dfa hdfa _ hlt]
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      repeat' split
      all_goals first | rfl | (exfalso; omega)

theorem initCache_explicit (dfa : DFA) (c : Cache) (hdfa : dfa.Wf)
    (h0 : c.trans = #[] ∧ c.starts = #[] ∧ c.states = #[] ∧ c.statesToId = {}) :
    ∃ c', (Lazy.initCache dfa).runOn c = (.ok (), c') ∧ c'.trans = initT dfa ∧
      c'.states = #[State.dead, State.dead, State.dead] ∧
      c'.starts = Array.replicate (startsLen dfa) dfa.unknownId ∧ c'.statesToId = initMap dfa ∧
      c'.sparses = c.sparses ∧ c'.stateSaver = c.stateSaver ∧ c'.progress = c.progress ∧
      c'.clearCount = c.clearCount ∧ c'.bytesSearched = c.bytesSearched ∧ c'.stackCapacity = c.stackCapacity ∧
      c'.misses = c.misses := by
  have hrun := initTail_run dfa hdfa
    { c with starts := c.starts ++ Array.replicate (startsLen dfa) dfa.unknownId } h0.1
  rw [initCache_eq, runOn_bind, runOn_modify]
  dsimp only
  rw [hrun]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show setAllT dfa dfa.quitId dfa.quitId (setAllT dfa dfa.deadId dfa.deadId
        (setAllT dfa dfa.unknownId dfa.unknownId (((c.trans ++ Array.replicate dfa.stride dfa.unknownId) ++
          Array.replicate dfa.stride dfa.unknownId) ++ Array.replicate dfa.stride dfa.unknownId))) = initT dfa
    rw [h0.1]; rfl
  · show ((c.states.push State.dead).push State.dead).push State.dead = _
    rw [h0.2.2.1]; rfl
  · show c.starts ++ _ = _
    rw [h0.2.1]; simp
  · show (((c.statesToId.insert State.dead dfa.unknownId).insert State.dead dfa.deadId).insert
        State.dead dfa.quitId).insert State.dead dfa.deadId = initMap dfa
    rw [h0.2.2.2]; rfl

theorem Lazy.initCache_ok (dfa : DFA) (c : Cache) (hdfa : dfa.Wf)
    (h0 : c.trans = #[] ∧ c.starts = #[] ∧ c.states = #[] ∧ c.statesToId = {})
    (hsp : c.sparses.set1.Wf dfa.nfa.states.size ∧ c.sparses.set2.Wf dfa.nfa.states.size)
    (hsv : ∀ id st, c.stateSaver = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead) :
    ∃ c', (Lazy.initCache dfa).runOn c = (.ok (), c') ∧ Cache.Ok dfa c' ∧ c'.states.size = 3 ∧
      c'.sparses = c.sparses ∧ c'.stateSaver = c.stateSaver ∧ c'.progress = c.progress ∧
      c'.clearCount = c.clearCount ∧ c'.bytesSearched = c.bytesSearched ∧ c'.stackCapacity = c.stackCapacity ∧
      c'.misses = c.misses := by
  obtain ⟨c', hr, hT, hS, hst, hM, hsp', hsv', hpr, hcc, hbs, hsc, hmi⟩ := initCache_explicit dfa c hdfa h0
  refine ⟨c', hr, initOk dfa hdfa c' hT hS hst hM (by rw [hsp']; exact hsp)
    (fun id st h => hsv id st (by rw [← hsv']; exact h)), by rw [hS]; rfl, hsp', hsv', hpr, hcc, hbs, hsc, hmi⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.initCache_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.initCache_ok


theorem Cache.new_ok (dfa : DFA) (hdfa : dfa.Wf) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) :
    Cache.Ok dfa (Cache.new dfa) ∧ (Cache.new dfa).progress = none ∧
      ∀ P, Cache.StartTagged dfa (Cache.new dfa) P := by
  have hs := (sparseSet_new_wf dfa.nfa.states.size hsz).1
  obtain ⟨c', hr, hT, hS, hst, hM, hsp', hsv', hpr, -⟩ := initCache_explicit dfa
    { sparses := Leangrep.RegexAutomata.Util.SparseSets.new dfa.nfa.states.size } hdfa ⟨rfl, rfl, rfl, rfl⟩
  have hn : Cache.new dfa = c' := by
    unfold Cache.new
    dsimp only
    rw [hr]
  rw [hn]
  have hsvn : c'.stateSaver = .none := hsv'
  refine ⟨initOk dfa hdfa c' hT hS hst hM (by rw [hsp']; exact ⟨hs, hs⟩)
    (fun id st h => by rw [hsvn] at h; cases h), hpr, fun P => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j hj hjs
    have := initT_mem dfa hdfa j (by rw [← hT]; exact hj)
    have ht := sentinel_tags dfa hdfa
    rcases this with rfl | rfl | rfl
    · rw [ht.1] at hjs; cases hjs
    · rw [ht.2.2.2.2.1] at hjs; cases hjs
    · rw [ht.2.2.2.2.2.2.2.1] at hjs; cases hjs
  · intro j hj hjs
    rw [hst] at hj
    simp at hj
    rw [hj.2, (sentinel_tags dfa hdfa).1] at hjs; cases hjs
  · intro s j hj hjs
    rw [hM] at hj
    by_cases h : s = State.dead
    · subst h
      rw [initMap_dead] at hj
      cases hj
      rw [(sentinel_tags dfa hdfa).2.2.2.2.1] at hjs; cases hjs
    · rw [initMap_ne dfa s h] at hj; cases hj
  · intro id st h; rw [hsvn] at h; cases h

/-- info: 'Leangrep.RegexAutomata.Hybrid.Cache.new_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cache.new_ok


theorem Cache.Ok.of_bytes (dfa : DFA) (c : Cache) (b : Nat) (p : Option SearchProgress) (hc : Cache.Ok dfa c) :
    Cache.Ok dfa { c with bytesSearched := b, progress := p } :=
  ⟨hc.shape, hc.sentinels, hc.states_ok, hc.map_sound, hc.dead_mapped, hc.trans_ok, hc.quit_ok, hc.starts_ok,
    hc.sparses_ok, hc.saver_ok, hc.rows_ne_dead, hc.pad⟩

theorem searchUpdate_some (c : Cache) (p : SearchProgress) (pos : Nat) (h : c.progress = some p) :
    ((Cache.searchUpdate pos).run c).2 = { c with progress := some { p with pos := pos } } := by
  simp [Cache.searchUpdate, h]; rfl

theorem searchFinish_some (c : Cache) (p : SearchProgress) (pos : Nat) (h : c.progress = some p) :
    ((Cache.searchFinish pos).run c).2 =
      { c with bytesSearched := c.bytesSearched + { p with pos := pos }.len, progress := none } := by
  simp [Cache.searchFinish, h]; rfl

theorem Cache.search_ok (dfa : DFA) (c : Cache) (pos : Nat) (hc : Cache.Ok dfa c) :
    (Cache.Ok dfa ((Cache.searchStart pos).run c).2 ∧ ((Cache.searchStart pos).run c).2.progress.isSome = true ∧
      Cache.Keeps dfa c ((Cache.searchStart pos).run c).2) ∧
    (c.progress.isSome = true →
      (Cache.Ok dfa ((Cache.searchUpdate pos).run c).2 ∧ ((Cache.searchUpdate pos).run c).2.progress.isSome = true ∧
        Cache.Keeps dfa c ((Cache.searchUpdate pos).run c).2) ∧
      (Cache.Ok dfa ((Cache.searchFinish pos).run c).2 ∧ Cache.Keeps dfa c ((Cache.searchFinish pos).run c).2)) := by
  refine ⟨⟨?_, rfl, fun P h => h⟩, fun hp => ?_⟩
  · exact Cache.Ok.of_bytes dfa c _ _ hc
  · cases hpr : c.progress with
    | none => rw [hpr] at hp; cases hp
    | some p =>
      rw [searchUpdate_some c p pos hpr, searchFinish_some c p pos hpr]
      exact ⟨⟨Cache.Ok.of_bytes dfa c c.bytesSearched _ hc, rfl, fun P h => h⟩, Cache.Ok.of_bytes dfa c _ _ hc, fun P h => h⟩


/-- info: 'Leangrep.RegexAutomata.Hybrid.Cache.search_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cache.search_ok


/-! ## P20.17g2b1: a row pushed keeps `Cache.Ok` (session 407) -/

theorem iter_mem (q : Util.Alphabet.ByteSet) (b : UInt8) : b ∈ q.iter.toList ↔ q.contains b = true := by
  unfold Util.Alphabet.ByteSet.iter
  rw [Array.toList_filterMap]
  simp [List.mem_filterMap, Array.toList_range]
  constructor
  · rintro ⟨a, -, h, rfl⟩; exact h
  · intro h; exact ⟨b.toNat, b.toNat_lt, by simpa using h, by simp⟩

theorem getCachedState_eq (dfa : DFA) (c : Cache) (j : LazyStateID) :
    dfa.getCachedState c j = c.states[j.asUsizeUntagged / dfa.stride]! := by
  unfold DFA.getCachedState
  rw [Nat.shiftRight_eq_div_pow]
  have : dfa.stride = 2 ^ dfa.stride2 := by
    show 1 <<< dfa.stride2 = _; rw [Nat.shiftLeft_eq]; omega
  rw [this]

theorem getByUnit_u8 (cl : Util.Alphabet.ByteClasses) (b : UInt8) : cl.getByUnit (.u8 b) = (cl.get b).toNat := by
  unfold Util.Alphabet.ByteClasses.getByUnit; rfl

theorem getCachedState_mono (dfa : DFA) (c c' : Cache) (j : LazyStateID) (hlt : j.asUsizeUntagged / dfa.stride < c.states.size)
    (hst : ∀ i, i < c.states.size → c'.states[i]! = c.states[i]!) :
    dfa.getCachedState c' j = dfa.getCachedState c j := by
  rw [getCachedState_eq, getCachedState_eq, hst _ hlt]

/-- A cache with at least these states, the first ones unchanged, accepts every ID this one accepts. -/
theorem Cache.IdOk_mono (dfa : DFA) (c c' : Cache) (j : LazyStateID) (hj : Cache.IdOk dfa c j)
    (hsz : c.states.size ≤ c'.states.size) (hst : ∀ i, i < c.states.size → c'.states[i]! = c.states[i]!) :
    Cache.IdOk dfa c' j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hj
  refine ⟨h1, by omega, ?_, h4, h5, h6, h7⟩
  rw [getCachedState_mono dfa c c' j h2 hst]; exact h3


/-- info: 'Leangrep.RegexAutomata.Hybrid.Cache.IdOk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cache.IdOk_mono

open Classical in
theorem qsetT_get (dfa : DFA) (id : LazyStateID) (T : Array LazyStateID) (j : Nat) :
    (qsetT dfa id T)[j]! = if (∃ b : UInt8, dfa.quitset.contains b = true ∧
        id.asUsizeUntagged + (dfa.classes.get b).toNat = j) ∧ j < T.size then dfa.quitId else T[j]! := by
  unfold qsetT
  rw [foldl_set_get (fun b => id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b))]
  simp only [getByUnit_u8, iter_mem]

open Classical in
theorem pt_get (dfa : DFA) (id' : LazyStateID) (T : Array LazyStateID) (j : Nat)
    (hS : dfa.isSentinel id' = false) :
    ((if (!dfa.quitset.isEmpty && !dfa.isSentinel id') = true then qsetT dfa id' else fun t => t) T)[j]! =
      if (∃ b : UInt8, dfa.quitset.contains b = true ∧
        id'.asUsizeUntagged + (dfa.classes.get b).toNat = j) ∧ j < T.size then dfa.quitId else T[j]! := by
  by_cases he : dfa.quitset.isEmpty = true
  · have hc := isEmpty_contains _ he
    have : ¬ ((∃ b : UInt8, dfa.quitset.contains b = true ∧
        id'.asUsizeUntagged + (dfa.classes.get b).toNat = j) ∧ j < T.size) := by
      rintro ⟨⟨b, hb, -⟩, -⟩; rw [hc b] at hb; cases hb
    rw [if_neg this]
    simp [he]
  · have : (!dfa.quitset.isEmpty && !dfa.isSentinel id') = true := by
      simp at he; simp [he, hS]
    rw [if_pos this, qsetT_get]

theorem qsetT_size (dfa : DFA) (id : LazyStateID) (T : Array LazyStateID) : (qsetT dfa id T).size = T.size := by
  unfold qsetT
  suffices ∀ (l : List UInt8) (t : Array LazyStateID),
      (l.foldl (fun t b => t.set! (id.asUsizeUntagged + dfa.classes.getByUnit (.u8 b)) dfa.quitId) t).size = t.size from this _ _
  intro l
  induction l with
  | nil => intro t; rfl
  | cons u l ih => intro t; simp only [List.foldl_cons]; rw [ih, Array.size_set!]

theorem mem_get_of_toList {α} [Inhabited α] (a : Array α) (j : α) (h : j ∈ a.toList) : ∃ k, k < a.size ∧ a[k]! = j := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  have hk' : k < a.size := by simpa using hk
  exact ⟨k, hk', by rw [getElem!_pos a k hk']; simp⟩

theorem trans_mem (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (hc : Cache.Ok dfa c) :
    ∀ j ∈ c.trans.toList, j = dfa.unknownId ∨ j = dfa.deadId ∨ j = dfa.quitId ∨ Cache.IdOk dfa c j := by
  intro j hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  have hk' : k < c.trans.size := by simpa using hk
  have hg : c.trans.toList[k] = c.trans[k]! := by
    rw [getElem!_pos c.trans k hk']; simp
  rw [hg]
  obtain ⟨⟨hsh1, hsh2, hsh3, hsh4⟩, hsent, -, -, -, htr, -, -, -, -, -, hpad⟩ := hc
  have hpos : 0 < dfa.stride := by have := hdfa.facts.2.2.2.1; omega
  have hkk := Nat.div_add_mod k dfa.stride
  have hr : k / dfa.stride < c.states.size := by
    rw [hsh1] at hk'; exact (Nat.div_lt_iff_lt_mul hpos).2 hk'
  have hc2 : k % dfa.stride < dfa.stride := Nat.mod_lt _ hpos
  have hk2 : k = k / dfa.stride * dfa.stride + k % dfa.stride := by rw [Nat.mul_comm]; exact hkk.symm
  generalize k / dfa.stride = i at hr hk2
  generalize k % dfa.stride = cls at hc2 hk2
  subst hk2
  by_cases hcls : cls < dfa.classes.alphabetLen
  · by_cases hi3 : 3 ≤ i
    · rcases htr i hi3 hr cls hcls with h | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · have := (hsent.2.2.2 cls hcls)
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · left; simpa using this.1
      · right; left; simpa using this.2.1
      · right; right; left; simpa [Nat.two_mul, Nat.add_assoc] using this.2.2
  · left; exact hpad i hr cls (by omega) hc2

theorem get?_insert_cases (m : Std.HashMap State LazyStateID) (a s : State) (v j : LazyStateID)
    (h : (m.insert a v).get? s = some j) : (s = a ∧ j = v) ∨ (s ≠ a ∧ m.get? s = some j) := by
  rw [Std.HashMap.get?_insert] at h
  by_cases hb : (a == s) = true
  · rw [if_pos hb] at h; left; exact ⟨(eq_of_beq hb).symm, (Option.some.inj h).symm⟩
  · rw [if_neg hb] at h; right
    exact ⟨fun e => hb (by rw [e]; exact beq_self_eq_true _), h⟩

theorem get?_insert_self (m : Std.HashMap State LazyStateID) (a : State) (v : LazyStateID) :
    (m.insert a v).get? a = some v := by
  rw [Std.HashMap.get?_insert, if_pos (beq_self_eq_true _)]

theorem get?_insert_ne (m : Std.HashMap State LazyStateID) (a s : State) (v : LazyStateID) (h : a ≠ s) :
    (m.insert a v).get? s = m.get? s := by
  rw [Std.HashMap.get?_insert, if_neg (fun hb => h (eq_of_beq hb))]

theorem pushId_facts (state : State) (id id' : LazyStateID) (hid' : id' = if state.isMatch then id.toMatch else id)
    (hid : id.isUnknown = false ∧ id.isDead = false ∧ id.isQuit = false ∧ id.isMatch = false) :
    id'.asUsizeUntagged = id.asUsizeUntagged ∧ id'.isUnknown = false ∧ id'.isDead = false ∧ id'.isQuit = false ∧
      id'.isMatch = state.isMatch ∧ id'.isStart = id.isStart := by
  cases hm : state.isMatch
  · rw [hm] at hid'; simp only [Bool.false_eq_true, ite_false] at hid'; subst hid'
    exact ⟨rfl, hid.1, hid.2.1, hid.2.2.1, hid.2.2.2, rfl⟩
  · rw [hm] at hid'; simp only [ite_true] at hid'; subst hid'
    exact ⟨LazyStateID.untagged_toMatch _, by simp [hid.1], by simp [hid.2.1], by simp [hid.2.2.1], by simp, by simp⟩

theorem notSentinel (dfa : DFA) (hdfa : dfa.Wf) (id' : LazyStateID) (n : Nat) (hn : 3 ≤ n)
    (hu : id'.asUsizeUntagged = n * dfa.stride) : dfa.isSentinel id' = false := by
  have hpos : 0 < dfa.stride := by have := hdfa.facts.2.2.2.1; have := hdfa.facts.2.2.1; omega
  have h3 : 3 * dfa.stride ≤ n * dfa.stride := Nat.mul_le_mul_right _ hn
  unfold DFA.isSentinel
  have e1 : (id' == dfa.unknownId) = false := by
    cases hb : (id' == dfa.unknownId); rfl
    exfalso; have := eq_of_beq hb
    rw [this, unknownId_untagged] at hu; omega
  have e2 : (id' == dfa.deadId) = false := by
    cases hb : (id' == dfa.deadId); rfl
    exfalso; have := eq_of_beq hb
    rw [this, deadId_untagged dfa hdfa] at hu; omega
  have e3 : (id' == dfa.quitId) = false := by
    cases hb : (id' == dfa.quitId); rfl
    exfalso; have := eq_of_beq hb
    rw [this, quitId_untagged dfa hdfa] at hu; omega
  rw [e1, e2, e3]; rfl

/-- `pushState` adds one row (the unknown ID in every entry, the quit ID at the classes of the quit bytes unless the ID
is a sentinel's) and one state, and keeps `Cache.Ok`; the old rows and states are unchanged, and a start tag satisfies
`P` in the new cache when it did in the old one and the new state satisfies `P`. -/
theorem Lazy.pushState_ok (dfa : DFA) (state : State) (id : LazyStateID) (c : Cache) (hdfa : dfa.Wf)
    (hc : Cache.Ok dfa c) (hs : state.Ok dfa.nfa) (hne : state ≠ State.dead)
    (hid : id.asUsizeUntagged = c.trans.size ∧ id.isUnknown = false ∧ id.isDead = false ∧ id.isQuit = false ∧
      id.isMatch = false) :
    ∃ j c', (Lazy.pushState dfa state id).runOn c = (.ok j, c') ∧ Cache.Ok dfa c' ∧ Cache.IdOk dfa c' j ∧
      dfa.getCachedState c' j = state ∧ c'.statesToId.get? state = some j ∧ j.isStart = id.isStart ∧
      c'.states.size = c.states.size + 1 ∧ (∀ i, i < c.states.size → c'.states[i]! = c.states[i]!) ∧
      (∀ i, i < c.trans.size → c'.trans[i]! = c.trans[i]!) ∧ c'.stateSaver = c.stateSaver ∧
      c'.progress = c.progress ∧ c'.clearCount = c.clearCount ∧
      ∀ P : State → Prop, P state → Cache.StartTagged dfa c P → Cache.StartTagged dfa c' P := by
  obtain ⟨hcov, hbd, hα, h2, h257, h4⟩ := hdfa.facts
  have hTM := trans_mem dfa hdfa c hc
  obtain ⟨⟨hsh1, hsh2, hsh3, hsh4⟩, hsent, hstok, hmap, hdead, htr, hqok, hstarts, hsp, hsav, hrne, hpad⟩ := hc
  have hpos : 0 < dfa.stride := by omega
  obtain ⟨hu0, hunk, hdd, hqq, hmm, hstt⟩ := pushId_facts state id _ rfl hid.2
  generalize hid' : (if state.isMatch then id.toMatch else id) = id' at hu0 hunk hdd hqq hmm hstt
  have hrun := pushState_run dfa state id id' c hid'.symm
  have hu : id'.asUsizeUntagged = c.states.size * dfa.stride := by rw [hu0, hid.1, hsh1]
  have hsentF := notSentinel dfa hdfa id' c.states.size hsh2 hu
  have hnS : c.trans.size = c.states.size * dfa.stride := hsh1
  -- the new table
  obtain ⟨T, hT⟩ : ∃ T, T = c.trans ++ Array.replicate dfa.stride dfa.unknownId := ⟨_, rfl⟩
  rw [← hT] at hrun
  have hTsz : T.size = c.trans.size + dfa.stride := by rw [hT, Array.size_append, Array.size_replicate]
  obtain ⟨pt, hpt⟩ : ∃ pt, pt = (if (!dfa.quitset.isEmpty && !dfa.isSentinel id') = true then qsetT dfa id' else fun t => t) T := ⟨_, rfl⟩
  rw [← hpt] at hrun
  have hptsz : pt.size = c.trans.size + dfa.stride := by
    rw [hpt]; split
    · rw [qsetT_size, hTsz]
    · exact hTsz
  have hptget := pt_get dfa id' T
  have hW : ∀ j, (∃ b : UInt8, dfa.quitset.contains b = true ∧ id'.asUsizeUntagged + (dfa.classes.get b).toNat = j) →
      c.states.size * dfa.stride ≤ j ∧ j < c.states.size * dfa.stride + dfa.classes.alphabetLen := by
    rintro j ⟨b, -, rfl⟩; have := hbd b; rw [hu]; omega
  have hold : ∀ j, j < c.trans.size → pt[j]! = c.trans[j]! := by
    intro j hj
    rw [hpt, hptget _ hsentF, if_neg, hT, getElem!_append_l _ _ _ hj]
    rintro ⟨hw, -⟩; have := (hW j hw).1; omega
  have hnewU : ∀ cls, cls < dfa.stride → (∀ b : UInt8, dfa.quitset.contains b = true → (dfa.classes.get b).toNat ≠ cls) →
      pt[c.states.size * dfa.stride + cls]! = dfa.unknownId := by
    intro cls hcls hno
    rw [hpt, hptget _ hsentF, if_neg, hT, getElem!_append_r _ _ _ (by omega)]
    · have : c.states.size * dfa.stride + cls - c.trans.size = cls := by omega
      rw [this]; exact getElem!_replicate' _ _ _ hcls
    · rintro ⟨⟨b, hb, he⟩, -⟩; rw [hu] at he; exact hno b hb (by omega)
  have hnewQ : ∀ b : UInt8, dfa.quitset.contains b = true → pt[c.states.size * dfa.stride + (dfa.classes.get b).toNat]! = dfa.quitId := by
    intro b hb
    rw [hpt, hptget _ hsentF, if_pos]
    refine ⟨⟨b, hb, by rw [hu]⟩, ?_⟩
    have := hbd b; rw [hTsz]; omega
  have hnew : ∀ cls, cls < dfa.classes.alphabetLen → pt[c.states.size * dfa.stride + cls]! = dfa.unknownId ∨
      (pt[c.states.size * dfa.stride + cls]! = dfa.quitId ∧ ∃ b : UInt8, dfa.quitset.contains b = true ∧ (dfa.classes.get b).toNat = cls) := by
    intro cls hcls
    by_cases hex : ∃ b : UInt8, dfa.quitset.contains b = true ∧ (dfa.classes.get b).toNat = cls
    · obtain ⟨b, hb, rfl⟩ := hex
      exact Or.inr ⟨hnewQ b hb, b, hb, rfl⟩
    · left; apply hnewU cls (by omega)
      intro b hb e; exact hex ⟨b, hb, e⟩
  -- the new cache
  obtain ⟨c', hc'⟩ : ∃ c' : Cache, c' = { c with
      trans := pt
      memoryUsageState := c.memoryUsageState + state.memoryUsage
      states := c.states.push state
      statesToId := c.statesToId.insert state id' } := ⟨_, rfl⟩
  rw [← hc'] at hrun
  have hc'T : c'.trans = pt := by rw [hc']
  have hc'S : c'.states = c.states.push state := by rw [hc']
  have hc'M : c'.statesToId = c.statesToId.insert state id' := by rw [hc']
  have hc'St : c'.starts = c.starts := by rw [hc']
  have hc'Sv : c'.stateSaver = c.stateSaver := by rw [hc']
  have hc'Sp : c'.sparses = c.sparses := by rw [hc']
  have hnewAny : ∀ k, c.trans.size ≤ k → k < pt.size → pt[k]! = dfa.unknownId ∨ pt[k]! = dfa.quitId := by
    intro k hk1 hk2
    rw [hpt, hptget _ hsentF]
    split
    · right; rfl
    · left; rw [hT, getElem!_append_r _ _ _ hk1]
      rw [hptsz] at hk2
      exact getElem!_replicate' _ _ _ (by omega)
  have hc'sz : c'.states.size = c.states.size + 1 := by rw [hc'S, Array.size_push]
  have hst : ∀ i, i < c.states.size → c'.states[i]! = c.states[i]! := by
    intro i hi; rw [hc'S]; exact getElem!_push_l _ _ _ hi
  have hstn : c'.states[c.states.size]! = state := by rw [hc'S]; exact getElem!_push_eq _ _
  have hmono : ∀ j, Cache.IdOk dfa c j → Cache.IdOk dfa c' j := fun j hj =>
    Cache.IdOk_mono dfa c c' j hj (by omega) hst
  have hgmono : ∀ j, Cache.IdOk dfa c j → dfa.getCachedState c' j = dfa.getCachedState c j := fun j hj =>
    getCachedState_mono dfa c c' j hj.2.1 hst
  have hdiv : id'.asUsizeUntagged / dfa.stride = c.states.size := by rw [hu]; exact Nat.mul_div_cancel _ hpos
  have hgnew : dfa.getCachedState c' id' = state := by rw [getCachedState_eq, hdiv, hstn]
  have hidok : Cache.IdOk dfa c' id' := by
    refine ⟨by rw [hu]; exact Nat.mul_mod_left _ _, by rw [hdiv]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgnew, hmm]
    · intro h; rw [hunk] at h; cases h
    · intro h; rw [hdd] at h; cases h
    · intro h; rw [hqq] at h; cases h
    · intro h; rw [hdiv] at h; omega
  have hmapnew : c'.statesToId.get? state = some id' := by rw [hc'M]; exact get?_insert_self _ _ _
  refine ⟨id', c', hrun, ?_, hidok, hgnew, hmapnew, hstt, hc'sz, ?_, fun i hi => by rw [hc'T]; exact hold i hi, by rw [hc'], by rw [hc'], by rw [hc'], ?_⟩
  · -- Cache.Ok
    refine ⟨⟨?_, by omega, hα, by rw [hc'St]; exact hsh4⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc'T, hptsz, hc'sz, hnS, Nat.succ_mul]
    · rw [hst 0 (by omega)]; exact hsent.1
    · rw [hst 1 (by omega)]; exact hsent.2.1
    · rw [hst 2 (by omega)]; exact hsent.2.2.1
    · intro cls hcls
      have h3 : 3 * dfa.stride ≤ c.states.size * dfa.stride := Nat.mul_le_mul_right _ hsh2
      obtain ⟨e1, e2, e3⟩ := hsent.2.2.2 cls hcls
      refine ⟨?_, ?_, ?_⟩
      · rw [hc'T, hold _ (by omega)]; exact e1
      · rw [hc'T, hold _ (by omega)]; exact e2
      · rw [hc'T, hold _ (by omega)]; exact e3
    · intro i hi
      by_cases hin : i < c.states.size
      · rw [hst i hin]; exact hstok i hin
      · have : i = c.states.size := by omega
        subst this; rw [hstn]; exact hs
    · intro s j hj
      rw [hc'M] at hj
      rcases get?_insert_cases _ _ _ _ _ hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact ⟨hidok, hgnew⟩
      · obtain ⟨h1, h2⟩ := hmap s j hj
        exact ⟨hmono j h1, by rw [hgmono j h1]; exact h2⟩
    · rw [hc'M, get?_insert_ne _ _ _ _ hne]; exact hdead
    · intro i hi3 hi cls hcls
      rw [hc'sz] at hi
      by_cases hin : i < c.states.size
      · have hlt : i * dfa.stride + cls < c.trans.size := by
          rw [hnS]
          have : (i + 1) * dfa.stride ≤ c.states.size * dfa.stride := Nat.mul_le_mul_right _ hin
          rw [Nat.succ_mul] at this; omega
        rw [hc'T, hold _ hlt, hst i hin]
        rcases htr i hi3 hin cls hcls with h | h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨h1, hmono _ h2, ?_⟩)
          obtain ⟨u, hu1, hu2, hu3, hu4⟩ := h3
          refine ⟨u, hu1, hu2, hu3, ?_⟩
          rw [hgmono _ h2, hu4]
      · have : i = c.states.size := by omega
        subst this
        rw [hc'T]
        rcases hnew cls hcls with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · intro i hi3 hi b hb
      rw [hc'sz] at hi
      by_cases hin : i < c.states.size
      · have hlt : i * dfa.stride + (dfa.classes.get b).toNat < c.trans.size := by
          rw [hnS]
          have : (i + 1) * dfa.stride ≤ c.states.size * dfa.stride := Nat.mul_le_mul_right _ hin
          have := hbd b
          rw [Nat.succ_mul] at *; omega
        rw [hc'T, hold _ hlt]; exact hqok i hi3 hin b hb
      · have : i = c.states.size := by omega
        subst this
        rw [hc'T]; exact hnewQ b hb
    · obtain ⟨hs1, hs2, hs3⟩ := hstarts
      have hsz6 : Start.len ≤ c.starts.size := by rw [hsh4]; omega
      have hmem : ∀ i, i < Start.len → c.starts[i]! ∈ c.starts.toList := by
        intro i hi
        rw [getElem!_pos c.starts i (by omega)]; simp
      have hmem2 : ∀ i, i < Start.len → c.starts[Start.len + i]! ∈ c.starts.toList := by
        intro i hi
        rw [getElem!_pos c.starts _ (by rw [hsh4]; omega)]; simp
      refine ⟨fun j hj => ?_, fun i st hi hst' => ?_, fun i st hi hst' => ?_⟩
      · rw [hc'St] at hj
        rcases hs1 j hj with h | h
        · exact Or.inl h
        · exact Or.inr (hmono j h)
      · rw [hc'St]
        rcases hs2 i st hi hst' with h | h
        · exact Or.inl h
        · rcases hs1 _ (hmem i hi) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by rw [hgmono _ h']; exact h)
      · rw [hc'St]
        rcases hs3 i st hi hst' with h | h
        · exact Or.inl h
        · rcases hs1 _ (hmem2 i hi) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by rw [hgmono _ h']; exact h)
    · rw [hc'Sp]; exact hsp
    · intro id st h; rw [hc'Sv] at h; exact hsav id st h
    · intro i hi3 hi
      rw [hc'sz] at hi
      by_cases hin : i < c.states.size
      · rw [hst i hin]; exact hrne i hi3 hin
      · have : i = c.states.size := by omega
        subst this; rw [hstn]; exact hne
    · intro i hi cls h1 h2
      rw [hc'sz] at hi
      by_cases hin : i < c.states.size
      · have hlt : i * dfa.stride + cls < c.trans.size := by
          rw [hnS]
          have : (i + 1) * dfa.stride ≤ c.states.size * dfa.stride := Nat.mul_le_mul_right _ hin
          rw [Nat.succ_mul] at this; omega
        rw [hc'T, hold _ hlt]; exact hpad i hin cls h1 h2
      · have : i = c.states.size := by omega
        subst this
        rw [hc'T]
        exact hnewU cls h2 (fun b _ e => by have := hbd b; omega)
  · intro i hi; exact hst i hi
  · intro P hP hST
    obtain ⟨hA, hB, hC, hD⟩ := hST
    obtain ⟨u1, -, -, -, d1, -, -, q1, -, -, -⟩ := sentinel_tags dfa hdfa
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj hjs
      obtain ⟨k, hk, rfl⟩ := mem_get_of_toList c'.trans j hj
      rw [hc'T] at hk hjs ⊢
      by_cases hko : k < c.trans.size
      · rw [hold k hko] at hjs ⊢
        have hm : c.trans[k]! ∈ c.trans.toList := by rw [getElem!_pos c.trans k hko]; simp
        rcases hTM _ hm with h | h | h | h
        · rw [h, u1] at hjs; cases hjs
        · rw [h, d1] at hjs; cases hjs
        · rw [h, q1] at hjs; cases hjs
        · rw [hgmono _ h]; exact hA _ hm hjs
      · rcases hnewAny k (by omega) hk with h | h
        · rw [h, u1] at hjs; cases hjs
        · rw [h, q1] at hjs; cases hjs
    · intro j hj hjs
      rw [hc'St] at hj
      rcases hstarts.1 j hj with h | h
      · rw [h, u1] at hjs; cases hjs
      · rw [hgmono _ h]; exact hB j hj hjs
    · intro s j hj hjs
      rw [hc'M] at hj
      rcases get?_insert_cases _ _ _ _ _ hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact hP
      · exact hC s j hj hjs
    · intro i st hi hjs
      rw [hc'Sv] at hi
      exact hD i st hi hjs

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.pushState_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.pushState_ok

theorem tryClear_cases (dfa : DFA) (c : Cache) :
    (∃ e, (Lazy.tryClearCache dfa).runOn c = (.error e, c)) ∨
      (Lazy.tryClearCache dfa).runOn c = (Lazy.clearCache dfa).runOn c := by
  unfold Lazy.tryClearCache
  simp only [runOn_bind, runOn_get]
  split
  · split
    · split
      · split
        · left; exact ⟨_, rfl⟩
        · right; rfl
      · left; exact ⟨_, rfl⟩
    · right; rfl
  · right; rfl

/-- Changing the saver to one that holds no bad state keeps `Cache.Ok`. -/
theorem Cache.Ok.setSaver {dfa : DFA} {c : Cache} (h : Cache.Ok dfa c) (sv : StateSaver)
    (hsv : ∀ id st, sv = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead) :
    Cache.Ok dfa { c with stateSaver := sv } :=
  { h with saver_ok := hsv }

theorem tagged_of (dfa : DFA) (c : Cache) (P : State → Prop) (h1 : ∀ x ∈ c.trans.toList, x.isStart = false)
    (h2 : ∀ x ∈ c.starts.toList, x.isStart = false)
    (h3 : ∀ s j, c.statesToId.get? s = some j → j.isStart = true → P s)
    (h4 : ∀ id st, c.stateSaver = .toSave id st → id.isStart = true → P st) : Cache.StartTagged dfa c P := by
  refine ⟨?_, ?_, h3, h4⟩
  · intro j hj hs; rw [h1 j hj] at hs; cases hs
  · intro j hj hs; rw [h2 j hj] at hs; cases hs

theorem initT_noStart (dfa : DFA) (hdfa : dfa.Wf) (j : LazyStateID) (hj : j ∈ (initT dfa).toList) : j.isStart = false := by
  obtain ⟨u1, -, -, -, d1, -, -, q1, -⟩ := sentinel_tags dfa hdfa
  rcases initT_mem dfa hdfa j hj with rfl | rfl | rfl <;> assumption

theorem initMap_noStart (dfa : DFA) (hdfa : dfa.Wf) (s : State) (j : LazyStateID)
    (h : (initMap dfa).get? s = some j) : j.isStart = false := by
  obtain ⟨u1, -, -, -, d1, -, -, q1, -⟩ := sentinel_tags dfa hdfa
  by_cases hs : s = State.dead
  · subst hs; rw [initMap_dead] at h; cases h; exact d1
  · rw [initMap_ne dfa s hs] at h; cases h

theorem starts_noStart (dfa : DFA) (hdfa : dfa.Wf) (j : LazyStateID)
    (h : j ∈ (Array.replicate (startsLen dfa) dfa.unknownId).toList) : j.isStart = false := by
  obtain ⟨u1, -⟩ := sentinel_tags dfa hdfa
  rw [Array.toList_replicate, List.mem_replicate] at h
  rw [h.2]; exact u1

/-- The ID a fresh row gets: untagged `n`, no sentinel or match tag, a start tag as `b` says. -/
theorem freshId_facts (n : Nat) (h : n < 2^27) (b : Bool) :
    (if b = true then (newUnchecked n).toStart else newUnchecked n).asUsizeUntagged = n ∧
    (if b = true then (newUnchecked n).toStart else newUnchecked n).isUnknown = false ∧
    (if b = true then (newUnchecked n).toStart else newUnchecked n).isDead = false ∧
    (if b = true then (newUnchecked n).toStart else newUnchecked n).isQuit = false ∧
    (if b = true then (newUnchecked n).toStart else newUnchecked n).isMatch = false ∧
    (if b = true then (newUnchecked n).toStart else newUnchecked n).isStart = b := by
  have hu : (newUnchecked n).asUsizeUntagged = n := by
    rw [LazyStateID.untagged_eq, LazyStateID.newUnchecked_val _ (by omega)]; exact Nat.mod_eq_of_lt h
  have t := fun k hk1 hk2 => newUnchecked_tag n h k hk1 hk2
  have e1 : (newUnchecked n).isUnknown = false := by rw [isUnknown_eq]; exact t 31 (by decide) (by decide)
  have e2 : (newUnchecked n).isDead = false := by rw [isDead_eq]; exact t 30 (by decide) (by decide)
  have e3 : (newUnchecked n).isQuit = false := by rw [isQuit_eq]; exact t 29 (by decide) (by decide)
  have e4 : (newUnchecked n).isMatch = false := by rw [isMatch_eq]; exact t 27 (by decide) (by decide)
  have e5 : (newUnchecked n).isStart = false := by rw [isStart_eq]; exact t 28 (by decide) (by decide)
  cases b
  · simp only [Bool.false_eq_true, ite_false]; exact ⟨hu, e1, e2, e3, e4, e5⟩
  · simp only [ite_true]
    exact ⟨by rw [untagged_toStart, hu], by simp [e1], by simp [e2], by simp [e3], by simp [e4], by simp⟩

/-- What `pushState` leaves besides what `Lazy.pushState_ok` says: the start table, the map, and the new row. -/
theorem pushState_struct (dfa : DFA) (hdfa : dfa.Wf) (state : State) (id j : LazyStateID) (c c' : Cache) (n : Nat)
    (hn : 3 ≤ n) (hid : id.asUsizeUntagged = n * dfa.stride ∧ id.isUnknown = false ∧ id.isDead = false ∧
      id.isQuit = false ∧ id.isMatch = false)
    (hrun : (Lazy.pushState dfa state id).runOn c = (.ok j, c')) :
    c'.starts = c.starts ∧ c'.statesToId = c.statesToId.insert state j ∧
      (∀ k, c.trans.size ≤ k → k < c'.trans.size → c'.trans[k]! = dfa.unknownId ∨ c'.trans[k]! = dfa.quitId) ∧
      c'.trans.size = c.trans.size + dfa.stride ∧ j.asUsizeUntagged = n * dfa.stride := by
  have hrun' := pushState_run dfa state id _ c rfl
  rw [hrun] at hrun'
  obtain ⟨hj1, hj2⟩ := Prod.mk.inj hrun'
  have hj1 := Except.ok.inj hj1
  subst hj1 hj2
  obtain ⟨hu0, -⟩ := pushId_facts state id _ rfl hid.2
  generalize (if state.isMatch then id.toMatch else id) = id' at hu0 ⊢
  have hj : dfa.isSentinel id' = false := notSentinel dfa hdfa id' n hn (by rw [hu0]; exact hid.1)
  obtain ⟨T, hT⟩ : ∃ T, T = c.trans ++ Array.replicate dfa.stride dfa.unknownId := ⟨_, rfl⟩
  rw [← hT]
  have hTsz : T.size = c.trans.size + dfa.stride := by rw [hT, Array.size_append, Array.size_replicate]
  obtain ⟨pt, hpt⟩ : ∃ pt, pt = (if (!dfa.quitset.isEmpty && !dfa.isSentinel id') = true then qsetT dfa id' else fun t => t) T := ⟨_, rfl⟩
  rw [← hpt]
  have hptsz : pt.size = c.trans.size + dfa.stride := by
    rw [hpt]; split
    · rw [qsetT_size, hTsz]
    · exact hTsz
  have hptget := pt_get dfa id' T
  refine ⟨rfl, rfl, ?_, hptsz, by rw [hu0]; exact hid.1⟩
  intro k hk1 hk2
  show pt[k]! = _ ∨ pt[k]! = _
  rw [hpt, hptget _ hj]
  split
  · right; rfl
  · left; rw [hT, getElem!_append_r _ _ _ hk1]
    rw [hptsz] at hk2
    exact getElem!_replicate' _ _ _ (by omega)

theorem clearCache_spec (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    ∃ c', (Lazy.clearCache dfa).runOn c = (.ok (), c') ∧ Cache.Pres dfa c c' ∧
      (∀ P, Cache.StartTagged dfa c P → Cache.StartTagged dfa c' P) ∧ c'.states.size ≤ 4 ∧
      c'.clearCount = c.clearCount + 1 ∧ (∀ id st, c'.stateSaver ≠ .toSave id st) ∧
      ∀ old st, c.stateSaver = .toSave old st → ∃ new, c'.stateSaver = .saved new ∧
        Cache.IdOk dfa c' new ∧ dfa.getCachedState c' new = st ∧ new.isStart = old.isStart := by
  obtain ⟨c1, hr, hT, hS, hst, hM, hsp', hsv', hpr, hcc, -⟩ := initCache_explicit dfa { c with
    trans := #[], starts := #[], states := #[], statesToId := {}, memoryUsageState := 0
    clearCount := c.clearCount + 1
    bytesSearched := 0
    progress := c.progress.map fun p => { p with start := p.pos } } hdfa ⟨rfl, rfl, rfl, rfl⟩
  have hsv1 : c1.stateSaver = c.stateSaver := hsv'
  have hpr1 : c1.progress = c.progress.map fun p => { p with start := p.pos } := hpr
  have hcc1 : c1.clearCount = c.clearCount + 1 := hcc
  have hOk1 : Cache.Ok dfa c1 := initOk dfa hdfa c1 hT hS hst hM (by rw [hsp']; exact hc.sparses_ok)
    (fun id st h => hc.saver_ok id st (by rw [← hsv1]; exact h))
  have hOk2 : Cache.Ok dfa { c1 with stateSaver := .none } := hOk1.setSaver _ (fun id st h => by cases h)
  have hprog : c1.progress.isSome = c.progress.isSome := by rw [hpr1, Option.isSome_map]
  unfold Lazy.clearCache
  simp only [runOn_bind, runOn_modify]
  rw [hr]
  dsimp only
  simp only [runOn_get]
  rw [hsv1]
  have hTag : ∀ P, Cache.StartTagged dfa { c1 with stateSaver := .none } P := by
    intro P
    refine tagged_of dfa _ P ?_ ?_ ?_ (fun id st h => by cases h)
    · intro j hj; exact initT_noStart dfa hdfa j (by rw [← hT]; exact hj)
    · intro j hj; exact starts_noStart dfa hdfa j (by rw [← hst]; exact hj)
    · intro s j hj hs
      rw [initMap_noStart dfa hdfa s j (by rw [← hM]; exact hj)] at hs; cases hs
  cases hsc : c.stateSaver with
  | none =>
    dsimp only
    refine ⟨_, rfl, ⟨hOk2, hprog⟩, fun P _ => hTag P, ?_, hcc1, ?_, ?_⟩
    · show c1.states.size ≤ 4; rw [hS]; decide
    · intro id st h; cases h
    · intro old st h; cases h
  | saved i =>
    dsimp only
    refine ⟨_, rfl, ⟨hOk2, hprog⟩, fun P _ => hTag P, ?_, hcc1, ?_, ?_⟩
    · show c1.states.size ≤ 4; rw [hS]; decide
    · intro id st h; cases h
    · intro old st h; cases h
  | toSave i s =>
    dsimp only
    obtain ⟨hs1, hs2⟩ := hc.saver_ok i s hsc
    have hsz : c1.trans.size = 3 * dfa.stride := by rw [hT, initT_size]
    have hfacts := hdfa.facts.2.2.2.2.2
    have hM27 : LazyStateID.MAX < 2^27 := by decide
    have hlt : c1.trans.size < 2^27 := by omega
    simp only [runOn_bind]
    rw [nextStateIdFresh_run { c1 with stateSaver := .none } (by show c1.trans.size ≤ _; omega)]
    dsimp only
    obtain ⟨hu, hu1, hu2, hu3, hu4, hu5⟩ := freshId_facts c1.trans.size hlt i.isStart
    obtain ⟨j, c3, hp, hOk3, hIdOk, hget, hmap, hjs, hsz3, hst3, htr3, hsv3, hpr3, hcc3, -⟩ :=
      Lazy.pushState_ok dfa s _ { c1 with stateSaver := .none } hdfa hOk2 hs1 hs2 ⟨hu, hu1, hu2, hu3, hu4⟩
    obtain ⟨hst3', hmap3, hnew3, htsz3, hju⟩ := pushState_struct dfa hdfa s _ j { c1 with stateSaver := .none } c3 3
      (Nat.le_refl _) ⟨by rw [hu]; exact hsz, hu1, hu2, hu3, hu4⟩ hp
    rw [hp]
    dsimp only
    have hjs' : j.isStart = i.isStart := by rw [hjs, hu5]
    obtain ⟨u1, -, -, -, d1, -, -, q1, -⟩ := sentinel_tags dfa hdfa
    have hnoS : ∀ x, x ∈ c3.trans.toList → x.isStart = false := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_get_of_toList c3.trans x hx
      by_cases hko : k < c1.trans.size
      · rw [htr3 k hko]
        have : c1.trans[k]! ∈ (initT dfa).toList := by
          rw [← hT, getElem!_pos c1.trans k hko]; simp
        exact initT_noStart dfa hdfa _ this
      · rcases hnew3 k (by show c1.trans.size ≤ k; omega) hk with h | h
        · rw [h]; exact u1
        · rw [h]; exact q1
    refine ⟨_, rfl, ⟨hOk3.setSaver _ (fun id st h => by cases h), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show c3.progress.isSome = _
      rw [hpr3]; exact hprog
    · intro P hP
      refine tagged_of dfa _ P hnoS ?_ ?_ (fun id st h => by cases h)
      · intro x hx
        rw [hst3'] at hx
        exact starts_noStart dfa hdfa x (by rw [← hst]; exact hx)
      · intro s' j' hj' hs'
        rw [hmap3] at hj'
        rcases get?_insert_cases _ _ _ _ _ hj' with ⟨h1, h2⟩ | ⟨-, hj'⟩
        · rw [h1]; rw [h2] at hs'
          exact hP.2.2.2 i s hsc (by rw [← hjs']; exact hs')
        · rw [initMap_noStart dfa hdfa s' j' (by rw [← hM]; exact hj')] at hs'; cases hs'
    · show c3.states.size ≤ 4
      rw [hsz3]; show c1.states.size + 1 ≤ 4; rw [hS]; decide
    · show c3.clearCount = _
      rw [hcc3]; exact hcc1
    · intro id st h; cases h
    · intro old st h
      cases h
      exact ⟨j, rfl, hIdOk, hget, hjs'⟩

theorem Lazy.tryClearCache_spec (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    Cache.Pres dfa c ((Lazy.tryClearCache dfa).runOn c).2 ∧ Cache.Keeps dfa c ((Lazy.tryClearCache dfa).runOn c).2 ∧
      ∀ x, ((Lazy.tryClearCache dfa).runOn c).1 = .ok x → ∀ old st, c.stateSaver = .toSave old st →
        ∃ new, ((Lazy.tryClearCache dfa).runOn c).2.stateSaver = .saved new ∧
          Cache.IdOk dfa ((Lazy.tryClearCache dfa).runOn c).2 new ∧
          dfa.getCachedState ((Lazy.tryClearCache dfa).runOn c).2 new = st ∧ new.isStart = old.isStart := by
  rcases tryClear_cases dfa c with ⟨e, he⟩ | h
  · rw [he]
    refine ⟨⟨hc, rfl⟩, fun P hP => hP, ?_⟩
    intro x hx
    cases hx
  · rw [h]
    obtain ⟨c', hr, hpres, hkeep, -, -, -, hsaved⟩ := clearCache_spec dfa c hdfa hc
    rw [hr]
    exact ⟨hpres, hkeep, fun x _ => hsaved⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.tryClearCache_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.tryClearCache_spec


theorem Lazy.tryClearCache_small (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    ∀ x, ((Lazy.tryClearCache dfa).runOn c).1 = .ok x →
      ((Lazy.tryClearCache dfa).runOn c).2.states.size ≤ 4 ∧
      ((Lazy.tryClearCache dfa).runOn c).2.clearCount = c.clearCount + 1 ∧
      ∀ id st, ((Lazy.tryClearCache dfa).runOn c).2.stateSaver ≠ .toSave id st := by
  intro x hx
  rcases tryClear_cases dfa c with ⟨e, he⟩ | h
  · rw [he] at hx
    cases hx
  · rw [h] at hx ⊢
    obtain ⟨c', hr, -, -, hsz, hcc, hsv, -⟩ := clearCache_spec dfa c hdfa hc
    rw [hr]
    exact ⟨hsz, hcc, hsv⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.tryClearCache_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.tryClearCache_small

/-- What an operation that may clear the cache did to the tables, on an `ok` exit: it did not clear (the count is
the same; the rows and table entries it had are unchanged, and a state waiting in the saver still waits), or it
cleared once (the count is one more, at most five rows are left, and a state that was waiting in the saver is
`saved` under an ID of the new cache that names it, with the start tag it had). -/
def Cache.Frame (dfa : DFA) (c c' : Cache) : Prop :=
  (c'.clearCount = c.clearCount ∧ c.states.size ≤ c'.states.size ∧
    (∀ i, i < c.states.size → c'.states[i]! = c.states[i]!) ∧ (∀ i, i < c.trans.size → c'.trans[i]! = c.trans[i]!) ∧
    ∀ id st, c.stateSaver = .toSave id st → c'.stateSaver = .toSave id st) ∨
  (c'.clearCount = c.clearCount + 1 ∧ c'.states.size ≤ 5 ∧
    ∀ id st, c.stateSaver = .toSave id st →
      ∃ new, c'.stateSaver = .saved new ∧ Cache.IdOk dfa c' new ∧ dfa.getCachedState c' new = st ∧
        new.isStart = id.isStart)

/-- `Cache.Frame`, with at most four rows left after a clear (the pushed state of `addState` is the fifth). -/
def Cache.Frame4 (dfa : DFA) (c c' : Cache) : Prop :=
  Cache.Frame dfa c c' ∧ (c'.clearCount = c.clearCount + 1 → c'.states.size ≤ 4)

theorem nextStateId_big (dfa : DFA) (c : Cache) (h : LazyStateID.MAX < c.trans.size) :
    (Lazy.nextStateId dfa).runOn c =
      (Lazy.tryClearCache dfa >>= fun _ => Lazy.nextStateIdFresh : LazyM CacheError LazyStateID).runOn c := by
  unfold Lazy.nextStateId
  simp only [runOn_bind, runOn_get, LazyStateID.new, show c.trans.size > LazyStateID.MAX from h, ite_true]

/-- What `nextStateId` does, in the three ways it can go: it fails (the clear failed), it takes the ID without
clearing, or it clears (and then the table is small). -/
theorem nextStateId_cases (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (∃ e, (Lazy.nextStateId dfa).runOn c = (.error e, c)) ∨
    (c.trans.size ≤ LazyStateID.MAX ∧
      (Lazy.nextStateId dfa).runOn c = (.ok (newUnchecked c.trans.size), c)) ∨
    (LazyStateID.MAX < c.trans.size ∧ ∃ c', Cache.Pres dfa c c' ∧
      (∀ P, Cache.StartTagged dfa c P → Cache.StartTagged dfa c' P) ∧
      c'.states.size ≤ 4 ∧ c'.clearCount = c.clearCount + 1 ∧ c'.trans.size ≤ LazyStateID.MAX ∧
      (∀ old st, c.stateSaver = .toSave old st → ∃ new, c'.stateSaver = .saved new ∧
        Cache.IdOk dfa c' new ∧ dfa.getCachedState c' new = st ∧ new.isStart = old.isStart) ∧
      (Lazy.nextStateId dfa).runOn c = (.ok (newUnchecked c'.trans.size), c')) := by
  by_cases h : c.trans.size ≤ LazyStateID.MAX
  · right; left
    refine ⟨h, ?_⟩
    unfold Lazy.nextStateId
    simp only [runOn_bind, runOn_get, LazyStateID.new, show ¬ (c.trans.size > LazyStateID.MAX) from by omega,
      ite_false, runOn_pure]
  · have hgt : LazyStateID.MAX < c.trans.size := by omega
    rw [nextStateId_big dfa c hgt]
    rcases tryClear_cases dfa c with ⟨e, he⟩ | hcl
    · left
      refine ⟨e, ?_⟩
      rw [runOn_bind, he]
    · right; right
      refine ⟨hgt, ?_⟩
      obtain ⟨c', hr, hpres, hkeep, hsz, hcc, -, hsaved⟩ := clearCache_spec dfa c hdfa hc
      have h4 := hdfa.facts.2.2.2.2.2
      have hle : c'.trans.size ≤ LazyStateID.MAX := by
        rw [hpres.1.shape.1]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hsz) h4
      refine ⟨c', hpres, hkeep, hsz, hcc, hle, hsaved, ?_⟩
      rw [runOn_bind, hcl, hr]
      exact nextStateIdFresh_run c' hle

theorem Lazy.nextStateId_spec (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    Cache.Pres dfa c ((Lazy.nextStateId dfa).runOn c).2 ∧ Cache.Keeps dfa c ((Lazy.nextStateId dfa).runOn c).2 ∧
      ∀ id, ((Lazy.nextStateId dfa).runOn c).1 = .ok id →
        id.asUsizeUntagged = ((Lazy.nextStateId dfa).runOn c).2.trans.size ∧ id.isUnknown = false ∧
        id.isDead = false ∧ id.isQuit = false ∧ id.isMatch = false ∧ id.isStart = false ∧
        Cache.Frame dfa c ((Lazy.nextStateId dfa).runOn c).2 ∧
        (c.trans.size ≤ LazyStateID.MAX → ((Lazy.nextStateId dfa).runOn c).2 = c) := by
  have hM : LazyStateID.MAX < 2^27 := by decide
  rcases nextStateId_cases dfa c hdfa hc with ⟨e, he⟩ | ⟨hle, hr⟩ | ⟨hgt, c', hP, hK, hsz, hcc, hle', hsv, hr⟩
  · rw [he]
    refine ⟨⟨hc, rfl⟩, fun P hP => hP, ?_⟩
    intro id hid
    cases hid
  · rw [hr]
    obtain ⟨hu, h1, h2, h3, h4, h5⟩ := freshId_facts c.trans.size (by omega) false
    simp only [Bool.false_eq_true, ite_false] at hu h1 h2 h3 h4 h5
    refine ⟨⟨hc, rfl⟩, fun P hP => hP, ?_⟩
    intro id hid
    obtain rfl := Except.ok.inj hid
    exact ⟨hu, h1, h2, h3, h4, h5, Or.inl ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩,
      fun _ => rfl⟩
  · rw [hr]
    obtain ⟨hu, h1, h2, h3, h4, h5⟩ := freshId_facts c'.trans.size (by omega) false
    simp only [Bool.false_eq_true, ite_false] at hu h1 h2 h3 h4 h5
    refine ⟨hP, hK, ?_⟩
    intro id hid
    obtain rfl := Except.ok.inj hid
    exact ⟨hu, h1, h2, h3, h4, h5, Or.inr ⟨hcc, by show c'.states.size ≤ 5; omega, hsv⟩, fun h => absurd h (by omega)⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.nextStateId_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.nextStateId_spec

theorem addState_fits (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c : Cache)
    (h : dfa.stateFitsInCache c state.memoryUsage = true) :
    (Lazy.addState dfa state idmap).runOn c =
      (Lazy.nextStateId dfa >>= fun id => Lazy.pushState dfa state (idmap id) :
        LazyM CacheError LazyStateID).runOn c := by
  unfold Lazy.addState
  simp only [runOn_bind, runOn_get, h, Bool.not_true, Bool.false_eq_true, ite_false]

theorem addState_nofit (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c : Cache)
    (h : dfa.stateFitsInCache c state.memoryUsage = false) :
    (Lazy.addState dfa state idmap).runOn c =
      (Lazy.tryClearCache dfa >>= fun _ => Lazy.nextStateId dfa >>= fun id => Lazy.pushState dfa state (idmap id) :
        LazyM CacheError LazyStateID).runOn c := by
  unfold Lazy.addState
  simp only [runOn_bind, runOn_get, h, Bool.not_false, ite_true]

theorem small_trans (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (hc : Cache.Ok dfa c) (hsz : c.states.size ≤ 4) :
    c.trans.size ≤ LazyStateID.MAX := by
  have h4 := hdfa.facts.2.2.2.2.2
  rw [hc.shape.1]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsz) h4

theorem fresh0 (n : Nat) (h : n ≤ LazyStateID.MAX) :
    (newUnchecked n).asUsizeUntagged = n ∧ (newUnchecked n).isUnknown = false ∧ (newUnchecked n).isDead = false ∧
      (newUnchecked n).isQuit = false ∧ (newUnchecked n).isMatch = false ∧ (newUnchecked n).isStart = false := by
  have hM : LazyStateID.MAX < 2^27 := by decide
  have := freshId_facts n (by omega) false
  simpa using this

/-- The last step of `addState`: `pushState` with the ID `idmap id₀`, where `id₀` is a fresh ID. -/
theorem addTail_spec (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c2 : Cache) (id0 : LazyStateID)
    (hdfa : dfa.Wf) (hc2 : Cache.Ok dfa c2) (hs : state.Ok dfa.nfa) (hne : state ≠ State.dead)
    (hid : ∀ j, idmap j = j ∨ idmap j = j.toStart)
    (h0 : id0.asUsizeUntagged = c2.trans.size ∧ id0.isUnknown = false ∧ id0.isDead = false ∧ id0.isQuit = false ∧
      id0.isMatch = false) :
    ∃ j c3, (Lazy.pushState dfa state (idmap id0)).runOn c2 = (.ok j, c3) ∧ Cache.Ok dfa c3 ∧
      c3.progress = c2.progress ∧
      (∀ P : State → Prop, P state → Cache.StartTagged dfa c2 P → Cache.StartTagged dfa c3 P) ∧
      Cache.IdOk dfa c3 j ∧ dfa.getCachedState c3 j = state ∧ c3.statesToId.get? state = some j ∧
      j.isStart = (idmap id0).isStart ∧ c3.states.size = c2.states.size + 1 ∧
      (∀ i, i < c2.states.size → c3.states[i]! = c2.states[i]!) ∧
      (∀ i, i < c2.trans.size → c3.trans[i]! = c2.trans[i]!) ∧ c3.stateSaver = c2.stateSaver ∧
      c3.clearCount = c2.clearCount := by
  have hid' : (idmap id0).asUsizeUntagged = c2.trans.size ∧ (idmap id0).isUnknown = false ∧
      (idmap id0).isDead = false ∧ (idmap id0).isQuit = false ∧ (idmap id0).isMatch = false := by
    obtain ⟨a, b, c, d, e⟩ := h0
    rcases hid id0 with h | h <;> rw [h]
    · exact ⟨a, b, c, d, e⟩
    · exact ⟨by rw [untagged_toStart]; exact a, by simp [b], by simp [c], by simp [d], by simp [e]⟩
  obtain ⟨j, c3, hr, hOk, hIdOk, hget, hmap, hstart, hsz, hrows, htr, hsv, hprog, hcc, hSt⟩ :=
    Lazy.pushState_ok dfa state (idmap id0) c2 hdfa hc2 hs hne hid'
  exact ⟨j, c3, hr, hOk, hprog, hSt, hIdOk, hget, hmap, hstart, hsz, hrows, htr, hsv, hcc⟩

/-- A `Frame4` from `c` to `c2`, then a `pushState` from `c2` to `c3`: a `Frame` from `c` to `c3`. -/
theorem Frame4.push (dfa : DFA) (c c2 c3 : Cache) (hc : Cache.Ok dfa c) (hc2 : Cache.Ok dfa c2)
    (hF : Cache.Frame4 dfa c c2) (hsz : c3.states.size = c2.states.size + 1)
    (hrows : ∀ i, i < c2.states.size → c3.states[i]! = c2.states[i]!)
    (htr : ∀ i, i < c2.trans.size → c3.trans[i]! = c2.trans[i]!) (hsv : c3.stateSaver = c2.stateSaver)
    (hcc : c3.clearCount = c2.clearCount) : Cache.Frame dfa c c3 := by
  obtain ⟨hFr, h4⟩ := hF
  rcases hFr with ⟨hcc2, hs, hr, ht, hsave⟩ | ⟨hcc2, -, hsave⟩
  · refine Or.inl ⟨by omega, by omega, fun i hi => (hrows i (by omega)).trans (hr i hi), fun i hi => ?_,
      fun id st h => by rw [hsv]; exact hsave id st h⟩
    have : c.trans.size ≤ c2.trans.size := by
      rw [hc.shape.1, hc2.shape.1]; exact Nat.mul_le_mul_right _ hs
    exact (htr i (by omega)).trans (ht i hi)
  · refine Or.inr ⟨by omega, by have := h4 hcc2; omega, fun id st h => ?_⟩
    obtain ⟨new, hsvd, hIdOk, hget, hstart⟩ := hsave id st h
    refine ⟨new, by rw [hsv]; exact hsvd, Cache.IdOk_mono dfa c2 c3 new hIdOk (by omega) hrows, ?_, hstart⟩
    rw [getCachedState_mono dfa c2 c3 new hIdOk.2.1 hrows]; exact hget

/-- `addState` up to the push: it fails, or it ends with a fresh ID `id₀` in a cache `c2` that `pushState` extends. -/
theorem addState_pre (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c : Cache)
    (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (∃ e c', (Lazy.addState dfa state idmap).runOn c = (.error e, c') ∧ Cache.Pres dfa c c' ∧ Cache.Keeps dfa c c') ∨
    (∃ id0 c2, (Lazy.addState dfa state idmap).runOn c = (Lazy.pushState dfa state (idmap id0)).runOn c2 ∧
      Cache.Pres dfa c c2 ∧ Cache.Keeps dfa c c2 ∧
      (id0.asUsizeUntagged = c2.trans.size ∧ id0.isUnknown = false ∧ id0.isDead = false ∧ id0.isQuit = false ∧
        id0.isMatch = false ∧ id0.isStart = false) ∧
      Cache.Frame4 dfa c c2 ∧
      (dfa.stateFitsInCache c state.memoryUsage = true → c.trans.size ≤ LazyStateID.MAX → c2 = c)) := by
  by_cases hf : dfa.stateFitsInCache c state.memoryUsage = true
  · rw [addState_fits dfa state idmap c hf, runOn_bind]
    rcases nextStateId_cases dfa c hdfa hc with ⟨e, he⟩ | ⟨hle, hr⟩ | ⟨hgt, c', hP, hK, hsz, hcc, hle', hsv, hr⟩
    · rw [he]
      exact Or.inl ⟨e, c, rfl, ⟨hc, rfl⟩, fun P h => h⟩
    · rw [hr]
      exact Or.inr ⟨_, c, rfl, ⟨hc, rfl⟩, fun P h => h, fresh0 _ hle,
        ⟨Or.inl ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩, fun h => absurd h (by omega)⟩,
        fun _ _ => rfl⟩
    · rw [hr]
      exact Or.inr ⟨_, c', rfl, hP, hK, fresh0 _ hle', ⟨Or.inr ⟨hcc, by omega, hsv⟩, fun _ => hsz⟩,
        fun _ h => absurd h (by omega)⟩
  · have hf' : dfa.stateFitsInCache c state.memoryUsage = false := by
      cases h : dfa.stateFitsInCache c state.memoryUsage
      · rfl
      · exact absurd h hf
    rw [addState_nofit dfa state idmap c hf', runOn_bind]
    rcases tryClear_cases dfa c with ⟨e, he⟩ | hcl
    · rw [he]
      exact Or.inl ⟨e, c, rfl, ⟨hc, rfl⟩, fun P h => h⟩
    · rw [hcl]
      obtain ⟨c1, hr1, hpres, hkeep, hsz, hcc, -, hsaved⟩ := clearCache_spec dfa c hdfa hc
      rw [hr1]
      dsimp only
      rw [runOn_bind]
      rcases nextStateId_cases dfa c1 hdfa hpres.1 with ⟨e, he⟩ | ⟨hle, hr⟩ | ⟨hgt, c', -, -, hsz', -, hle', -, -⟩
      · rw [he]
        exact Or.inl ⟨e, c1, rfl, hpres, hkeep⟩
      · rw [hr]
        exact Or.inr ⟨_, c1, rfl, hpres, hkeep, fresh0 _ hle, ⟨Or.inr ⟨hcc, by omega, hsaved⟩, fun _ => hsz⟩,
          fun h => by rw [hf'] at h; cases h⟩
      · exact absurd (small_trans dfa hdfa c1 hpres.1 hsz) (by omega)

theorem Lazy.addState_spec (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c : Cache)
    (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) (hs : state.Ok dfa.nfa) (hne : state ≠ State.dead)
    (hid : ∀ j, idmap j = j ∨ idmap j = j.toStart) :
    Cache.Pres dfa c ((Lazy.addState dfa state idmap).runOn c).2 ∧
      (∀ P : State → Prop, P state → Cache.StartTagged dfa c P →
        Cache.StartTagged dfa ((Lazy.addState dfa state idmap).runOn c).2 P) ∧
      ∀ j, ((Lazy.addState dfa state idmap).runOn c).1 = .ok j →
        Cache.IdOk dfa ((Lazy.addState dfa state idmap).runOn c).2 j ∧
        dfa.getCachedState ((Lazy.addState dfa state idmap).runOn c).2 j = state ∧
        ((Lazy.addState dfa state idmap).runOn c).2.statesToId.get? state = some j ∧
        ((∀ j, idmap j = j) → j.isStart = false) ∧
        Cache.Frame dfa c ((Lazy.addState dfa state idmap).runOn c).2 ∧
        (dfa.stateFitsInCache c state.memoryUsage = true → c.trans.size ≤ LazyStateID.MAX →
          ((Lazy.addState dfa state idmap).runOn c).2.clearCount = c.clearCount) := by
  rcases addState_pre dfa state idmap c hdfa hc with ⟨e, c', hrun, hP, hK⟩ | ⟨id0, c2, hrun, hP, hK, h0, hF, hfit⟩
  · rw [hrun]
    refine ⟨hP, fun P _ hSt => hK P hSt, ?_⟩
    intro j hj
    cases hj
  · obtain ⟨j', c3, hpush, hOk3, hprog, hSt, hIdOk, hget, hmap, hstart, hsz3, hrows, htr, hsv, hcc3⟩ :=
      addTail_spec dfa state idmap c2 id0 hdfa hP.1 hs hne hid ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩
    rw [hrun, hpush]
    refine ⟨⟨hOk3, by rw [hprog]; exact hP.2⟩, fun P hPs hStt => hSt P hPs (hK P hStt), ?_⟩
    intro j hj
    obtain rfl := Except.ok.inj hj
    refine ⟨hIdOk, hget, hmap, fun hall => ?_, Frame4.push dfa c c2 c3 hc hP.1 hF hsz3 hrows htr hsv hcc3,
      fun hf hle => ?_⟩
    · rw [hstart, hall id0]; exact h0.2.2.2.2.2
    · show c3.clearCount = c.clearCount
      rw [hcc3, hfit hf hle]

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.addState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.addState_spec

/-- `addBuilderState` finds the state in the map (the cache is unchanged) or adds it with `addState`. -/
theorem addBuilder_cases (dfa : DFA) (builder : StateBuilderNFA) (idmap : LazyStateID → LazyStateID) (c : Cache) :
    (∃ cid, c.statesToId.get? builder.toState = some cid ∧
      (Lazy.addBuilderState dfa builder idmap).runOn c = (.ok cid, c)) ∨
    (c.statesToId.get? builder.toState = none ∧
      (Lazy.addBuilderState dfa builder idmap).runOn c = (Lazy.addState dfa builder.toState idmap).runOn c) := by
  unfold Lazy.addBuilderState
  simp only [runOn_bind, runOn_get]
  cases h : c.statesToId.get? (⟨builder.asBytes⟩ : State) with
  | some cid => left; exact ⟨cid, h, rfl⟩
  | none => right; exact ⟨h, rfl⟩

/-- A `pushState` of a state under an ID that is not start-tagged keeps `Cache.Keeps`: no start-tagged element of the
table, the start table or the map names a state that changed, and the new ID has no start tag. -/
theorem pushState_keeps (dfa : DFA) (state : State) (id : LazyStateID) (c : Cache) (hdfa : dfa.Wf)
    (hc : Cache.Ok dfa c) (hs : state.Ok dfa.nfa) (hne : state ≠ State.dead)
    (hid : id.asUsizeUntagged = c.trans.size ∧ id.isUnknown = false ∧ id.isDead = false ∧ id.isQuit = false ∧
      id.isMatch = false) (hst : id.isStart = false) (j : LazyStateID) (c' : Cache)
    (hrun : (Lazy.pushState dfa state id).runOn c = (.ok j, c')) : Cache.Keeps dfa c c' := by
  have hTM := trans_mem dfa hdfa c hc
  obtain ⟨j', c'', hr, -, -, -, -, hstart, -, hrows, htr, hsv, -, -, -⟩ :=
    Lazy.pushState_ok dfa state id c hdfa hc hs hne hid
  rw [hr] at hrun
  obtain ⟨hj, hc'⟩ := Prod.mk.inj hrun
  have hj := Except.ok.inj hj
  subst hj hc'
  have hn3 := hc.shape.2.1
  have hid' : id.asUsizeUntagged = c.states.size * dfa.stride ∧ id.isUnknown = false ∧ id.isDead = false ∧
      id.isQuit = false ∧ id.isMatch = false := by
    refine ⟨?_, hid.2⟩
    rw [hid.1, hc.shape.1]
  obtain ⟨hSt, hM, hNew, -, -⟩ := pushState_struct dfa hdfa state id j' c c'' c.states.size hn3 hid' hr
  have hgmono : ∀ x, Cache.IdOk dfa c x → dfa.getCachedState c'' x = dfa.getCachedState c x :=
    fun x hx => getCachedState_mono dfa c c'' x hx.2.1 hrows
  obtain ⟨u1, -, -, -, d1, -, -, q1, -⟩ := sentinel_tags dfa hdfa
  intro P ⟨hA, hB, hC, hD⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxs
    obtain ⟨k, hk, rfl⟩ := mem_get_of_toList c''.trans x hx
    by_cases hko : k < c.trans.size
    · rw [htr k hko] at hxs ⊢
      have hm : c.trans[k]! ∈ c.trans.toList := by rw [getElem!_pos c.trans k hko]; simp
      rcases hTM _ hm with h | h | h | h
      · rw [h, u1] at hxs; cases hxs
      · rw [h, d1] at hxs; cases hxs
      · rw [h, q1] at hxs; cases hxs
      · rw [hgmono _ h]; exact hA _ hm hxs
    · rcases hNew k (by omega) hk with h | h
      · rw [h, u1] at hxs; cases hxs
      · rw [h, q1] at hxs; cases hxs
  · intro x hx hxs
    rw [hSt] at hx
    rcases hc.starts_ok.1 x hx with h | h
    · rw [h, u1] at hxs; cases hxs
    · rw [hgmono _ h]; exact hB x hx hxs
  · intro s x hx hxs
    rw [hM] at hx
    rcases get?_insert_cases _ _ _ _ _ hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
    · rw [hstart, hst] at hxs; cases hxs
    · exact hC s x hx hxs
  · intro i st hi hxs
    rw [hsv] at hi
    exact hD i st hi hxs

theorem Lazy.addBuilderState_frame (dfa : DFA) (builder : StateBuilderNFA) (idmap : LazyStateID → LazyStateID)
    (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) (hb : builder.toState.Ok dfa.nfa)
    (hid : ∀ j, idmap j = j ∨ idmap j = j.toStart) :
    ∀ j, ((Lazy.addBuilderState dfa builder idmap).runOn c).1 = .ok j →
      Cache.Frame dfa c ((Lazy.addBuilderState dfa builder idmap).runOn c).2 ∧
      (dfa.stateFitsInCache c builder.toState.memoryUsage = true → c.trans.size ≤ LazyStateID.MAX →
        ((Lazy.addBuilderState dfa builder idmap).runOn c).2.clearCount = c.clearCount) := by
  intro j hj
  rcases addBuilder_cases dfa builder idmap c with ⟨cid, -, hr⟩ | ⟨hnone, hr⟩
  · rw [hr]
    exact ⟨Or.inl ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩, fun _ _ => rfl⟩
  · have hne : builder.toState ≠ State.dead := by
      intro h
      rw [h, hc.dead_mapped] at hnone
      cases hnone
    rw [hr] at hj ⊢
    obtain ⟨-, -, hspec⟩ := Lazy.addState_spec dfa builder.toState idmap c hdfa hc hb hne hid
    obtain ⟨-, -, -, -, hF, hcc⟩ := hspec j hj
    exact ⟨hF, hcc⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.addBuilderState_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.addBuilderState_frame

theorem Lazy.addState_keeps (dfa : DFA) (state : State) (idmap : LazyStateID → LazyStateID) (c : Cache)
    (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) (hs : state.Ok dfa.nfa) (hne : state ≠ State.dead)
    (hid : ∀ j, idmap j = j) :
    Cache.Keeps dfa c ((Lazy.addState dfa state idmap).runOn c).2 := by
  rcases addState_pre dfa state idmap c hdfa hc with ⟨e, c', hrun, hP, hK⟩ | ⟨id0, c2, hrun, hP, hK, h0, hF, hfit⟩
  · rw [hrun]; exact hK
  · have h0' := h0
    obtain ⟨j', c3, hpush, -⟩ :=
      addTail_spec dfa state idmap c2 id0 hdfa hP.1 hs hne (fun j => Or.inl (hid j))
        ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩
    rw [hrun, hpush]
    intro P hPt
    refine pushState_keeps dfa state (idmap id0) c2 hdfa hP.1 hs hne ?_ ?_ j' c3 hpush P (hK P hPt)
    · rw [hid id0]; exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩
    · rw [hid id0]; exact h0.2.2.2.2.2

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.addState_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.addState_keeps

theorem Lazy.addBuilderState_spec (dfa : DFA) (builder : StateBuilderNFA) (idmap : LazyStateID → LazyStateID)
    (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) (hb : builder.toState.Ok dfa.nfa)
    (hid : ∀ j, idmap j = j ∨ idmap j = j.toStart) :
    Cache.Pres dfa c ((Lazy.addBuilderState dfa builder idmap).runOn c).2 ∧
      ((∀ j, idmap j = j) → Cache.Keeps dfa c ((Lazy.addBuilderState dfa builder idmap).runOn c).2) ∧
      (∀ P : State → Prop, P builder.toState → Cache.StartTagged dfa c P →
        Cache.StartTagged dfa ((Lazy.addBuilderState dfa builder idmap).runOn c).2 P) ∧
      ∀ j, ((Lazy.addBuilderState dfa builder idmap).runOn c).1 = .ok j →
        Cache.IdOk dfa ((Lazy.addBuilderState dfa builder idmap).runOn c).2 j ∧
        dfa.getCachedState ((Lazy.addBuilderState dfa builder idmap).runOn c).2 j = builder.toState ∧
        ((Lazy.addBuilderState dfa builder idmap).runOn c).2.statesToId.get? builder.toState = some j := by
  rcases addBuilder_cases dfa builder idmap c with ⟨cid, hget, hr⟩ | ⟨hnone, hr⟩
  · rw [hr]
    refine ⟨⟨hc, rfl⟩, fun _ P h => h, fun P _ h => h, ?_⟩
    intro j hj
    have hj := Except.ok.inj hj
    subst hj
    obtain ⟨h1, h2⟩ := hc.map_sound builder.toState cid hget
    exact ⟨h1, h2, hget⟩
  · have hne : builder.toState ≠ State.dead := by
      intro h
      rw [h, hc.dead_mapped] at hnone
      cases hnone
    rw [hr]
    obtain ⟨hP, hSt, hspec⟩ := Lazy.addState_spec dfa builder.toState idmap c hdfa hc hb hne hid
    refine ⟨hP, fun hall => Lazy.addState_keeps dfa builder.toState idmap c hdfa hc hb hne hall, hSt, ?_⟩
    intro j hj
    obtain ⟨h1, h2, h3, -⟩ := hspec j hj
    exact ⟨h1, h2, h3⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.addBuilderState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.addBuilderState_spec

/-! ## P20.17g2d1 (session 411): `Lazy.cacheNextState_tags` -/

/-- The builder `cacheNextState` makes (with the sparse sets taken out of the cache: `next` gets them, the cache holds `default`). -/
def cnsB (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) :
    StateBuilderNFA × Util.SparseSets × Stack :=
  Util.Determinize.next dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity }
    (dfa.getCachedState c current) u StateBuilderEmpty.new

/-- The cache after `next`: the sparse sets and the stack's capacity put back, one more miss. -/
def cnsC2 (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) : Cache :=
  { c with misses := c.misses + 1, sparses := (cnsB dfa current u c).2.1, stackCapacity := (cnsB dfa current u c).2.2.cap }

/-- Whether `cacheNextState` saves `current` before `addBuilderState`. -/
def cnsSaving (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) : Bool :=
  !dfa.stateFitsInCache (cnsC2 dfa current u c) (cnsB dfa current u c).1.asBytes.size ||
    decide ((cnsC2 dfa current u c).trans.size ≥ LazyStateID.MAX)

/-- The cache `addBuilderState` is called on. -/
def cnsC3 (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) : Cache :=
  if cnsSaving dfa current u c then
    { cnsC2 dfa current u c with stateSaver := .toSave current (dfa.getCachedState (cnsC2 dfa current u c) current) }
  else cnsC2 dfa current u c

/-- `modifyGet` in `LazyM`. -/
theorem runOn_modifyGet {ε α} (f : Cache → α × Cache) (c : Cache) :
    (modifyGet f : LazyM ε α).runOn c = (.ok (f c).1, (f c).2) := rfl

/-- An `ok` exit of `cacheNextState` is `addBuilderState`'s `ok` exit on the cache `cnsC3`. -/
theorem cns_ok_add (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (j : LazyStateID)
    (h : ((Lazy.cacheNextState dfa current u).runOn c).1 = .ok j) :
    ∃ c4, (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) = (.ok j, c4) := by
  unfold Lazy.cacheNextState at h
  simp only [runOn_bind, runOn_get, runOn_modify, runOn_modifyGet] at h
  split at h
  · rename_i hs
    simp only [runOn_bind, runOn_lift] at h
    split at h
    · rename_i a c' heq
      have ha : (Except.ok a : Except CacheError LazyStateID) = Except.ok j := h
      obtain rfl := Except.ok.inj ha
      have hS : cnsSaving dfa current u c = true := hs
      refine ⟨c', ?_⟩
      simp only [cnsC3, hS, ↓reduceIte]
      exact heq
    · simp at h
  · rename_i hs
    simp only [runOn_bind, runOn_lift] at h
    split at h
    · rename_i a c' heq
      have ha : (Except.ok a : Except CacheError LazyStateID) = Except.ok j := h
      obtain rfl := Except.ok.inj ha
      have hS : ¬ cnsSaving dfa current u c = true := hs
      refine ⟨c', ?_⟩
      simp only [cnsC3, hS, Bool.false_eq_true, ↓reduceIte]
      exact heq
    · simp at h

/-- The sparse sets `nextTail` returns are `Wf`. -/
theorem nextTail_sparses (nfa : NFA) (kind : MatchKind) (unit : Util.Alphabet.Unit) (s1 s2 : Util.SparseSet) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hs1 : s1.Wf nfa.states.size)
    (hs2 : s2.Wf nfa.states.size) (hstack : stack.items = #[]) :
    (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.1.set1.Wf nfa.states.size ∧
      (nextTail nfa kind unit StateBuilderEmpty.new s1 s2 stack).2.1.set2.Wf nfa.states.size := by
  obtain ⟨lh, hz⟩ := tailBuilder_zinv nfa unit
  obtain ⟨hw2, -, -, -, -⟩ := nextLoop_valid nfa kind unit s1 s2 (tailBuilder nfa unit StateBuilderEmpty.new) lh
    stack hwf hsz hz.1 (by have := hz.2.1; omega) hs1 hs2 hstack
  rw [nextTail_eq]
  generalize nextLoop nfa kind unit s1 (tailBuilder nfa unit StateBuilderEmpty.new) stack s2 = L at hw2 ⊢
  obtain ⟨B, stk, S2⟩ := L
  dsimp only at hw2 ⊢
  obtain ⟨B', he, -⟩ := tailFinish_cases nfa unit s1 B stk S2
  rw [he]
  exact ⟨hs1, hw2⟩

/-- The sparse sets `next` returns are `Wf`. -/
theorem next_sparses (nfa : NFA) (kind : MatchKind) (sparses : Util.SparseSets) (stack : Stack) (S : State)
    (u : Util.Alphabet.Unit) (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hS : S.Ok nfa)
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[]) :
    (next nfa kind sparses stack S u StateBuilderEmpty.new).2.1.set1.Wf nfa.states.size ∧
      (next nfa kind sparses stack S u StateBuilderEmpty.new).2.1.set2.Wf nfa.states.size :=
  next_head nfa kind sparses stack S u StateBuilderEmpty.new
    (fun r => r.2.1.set1.Wf nfa.states.size ∧ r.2.1.set2.Wf nfa.states.size) hwf hsz hS hs1 hs2 hstack
    (fun s1 s2 stk w1 w2 _ k1 _ => nextTail_sparses nfa kind u s1 s2 stk hwf hsz w1 w2 k1)


theorem Lazy.cacheNextState_tags (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hcur : Cache.IdOk dfa c current ∧ 3 ≤ current.asUsizeUntagged / dfa.stride)
    (hu : dfa.classes.getByUnit u < dfa.classes.alphabetLen)
    (hq : ∀ b, u = .u8 b → dfa.quitset.contains b = false)
    (he : ∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1) :
    ∀ j, ((Lazy.cacheNextState dfa current u).runOn c).1 = .ok j → j.isUnknown = false ∧ j.isQuit = false := by
  intro j hj
  obtain ⟨c4, hadd⟩ := cns_ok_add dfa current u c j hj
  obtain ⟨hid1, hrow⟩ := hcur
  have hSok : (dfa.getCachedState c current).Ok dfa.nfa := by
    rw [getCachedState_eq]; exact hc.states_ok _ hid1.2.1
  have hSne : dfa.getCachedState c current ≠ State.dead := by
    rw [getCachedState_eq]; exact hc.rows_ne_dead _ hrow hid1.2.1
  have hstack : ({ cap := c.stackCapacity } : Stack).items = #[] := rfl
  have hbuild : (cnsB dfa current u c).1.toState = succState dfa.nfa dfa.config.getMatchKind
      (dfa.getCachedState c current) u :=
    next_scratch dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
      hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hb : (cnsB dfa current u c).1.toState.Ok dfa.nfa := by
    rw [hbuild]; exact next_ok dfa.nfa dfa.config.getMatchKind _ u hwf hsz hSok
  have hsp := next_sparses dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
    hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hc2 : Cache.Ok dfa (cnsC2 dfa current u c) := { hc with sparses_ok := hsp }
  have hc3 : Cache.Ok dfa (cnsC3 dfa current u c) := by
    unfold cnsC3
    split
    · exact Cache.Ok.setSaver hc2 _ (fun id st h => by
        obtain ⟨-, rfl⟩ := StateSaver.toSave.inj h
        exact ⟨hSok, hSne⟩)
    · exact hc2
  obtain ⟨hP, -, -, hspec⟩ := Lazy.addBuilderState_spec dfa (cnsB dfa current u c).1 id (cnsC3 dfa current u c)
    hdfa hc3 hb (fun _ => Or.inl rfl)
  have hj' := hspec j (by rw [hadd])
  rw [hadd] at hP hj'
  obtain ⟨hI, hS4, hmap⟩ := hj'
  have hok4 : Cache.Ok dfa c4 := hP.1
  have hdm := hok4.dead_mapped
  obtain ⟨-, -, -, -, -, -, hdq, -⟩ := sentinel_tags dfa hdfa
  have hdu := deadId_unknown dfa hdfa
  constructor
  · cases hju : j.isUnknown
    · rfl
    exfalso
    have hjj := hI.2.2.2.1 hju
    have hrow0 : j.asUsizeUntagged / dfa.stride = 0 := by
      rw [hjj, unknownId_untagged]; exact Nat.zero_div _
    have hdead : dfa.getCachedState c4 j = State.dead := by
      rw [getCachedState_eq, hrow0]; exact hok4.sentinels.1
    rw [hdead] at hS4
    rw [← hS4, hdm] at hmap
    have := Option.some.inj hmap
    rw [this] at hdu
    rw [hju] at hdu; cases hdu
  · cases hjq : j.isQuit
    · rfl
    exfalso
    have hjj := hI.2.2.2.2.2.1 hjq
    have hrow2 : j.asUsizeUntagged / dfa.stride = 2 := by
      rw [hjj, quitId_untagged dfa hdfa]
      have : 0 < dfa.stride := by
        have e : dfa.stride = 2 ^ dfa.stride2 := by
          show 1 <<< dfa.stride2 = _; rw [Nat.shiftLeft_eq]; omega
        rw [e]; exact Nat.two_pow_pos _
      exact Nat.mul_div_cancel _ this
    have hdead : dfa.getCachedState c4 j = State.dead := by
      rw [getCachedState_eq, hrow2]; exact hok4.sentinels.2.2.1
    rw [hdead] at hS4
    rw [← hS4, hdm] at hmap
    have := Option.some.inj hmap
    rw [this] at hdq
    rw [hjq] at hdq; cases hdq

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.cacheNextState_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.cacheNextState_tags


/-! ## P20.17g2d2 (session 414): `Lazy.cacheNextState_spec` -/

def svId : StateSaver → LazyStateID
  | .saved id => id
  | .toSave id _ => id
  | .none => default

theorem cns_err (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (e : CacheError) (c4 : Cache)
    (h : (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) = (.error e, c4)) :
    (Lazy.cacheNextState dfa current u).runOn c = (.error e, c4) := by
  unfold Lazy.cacheNextState
  simp only [runOn_bind, runOn_get, runOn_modify, runOn_modifyGet]
  split
  · rename_i hs
    have hS : cnsSaving dfa current u c = true := hs
    simp only [runOn_bind, runOn_lift]
    split
    · rename_i a c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, ↓reduceIte] at h'; exact h')
      cases h2
    · rename_i e' c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, ↓reduceIte] at h'; exact h')
      cases h2; rfl
  · rename_i hs
    have hS : ¬ cnsSaving dfa current u c = true := hs
    simp only [runOn_bind, runOn_lift]
    split
    · rename_i a c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, Bool.false_eq_true, ↓reduceIte] at h'; exact h')
      cases h2
    · rename_i e' c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, Bool.false_eq_true, ↓reduceIte] at h'; exact h')
      cases h2; rfl

/-- The cache `cacheNextState` leaves after an `ok` exit of `addBuilderState`. -/
def cnsFin (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (j : LazyStateID) (c4 : Cache) : Cache :=
  if cnsSaving dfa current u c then
    { c4 with stateSaver := StateSaver.none, trans := c4.trans.set! ((svId c4.stateSaver).asUsizeUntagged + dfa.classes.getByUnit u) j }
  else { c4 with trans := c4.trans.set! (current.asUsizeUntagged + dfa.classes.getByUnit u) j }

theorem cns_okc (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (j : LazyStateID) (c4 : Cache)
    (h : (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) = (.ok j, c4)) :
    (Lazy.cacheNextState dfa current u).runOn c = (.ok j, cnsFin dfa current u c j c4) := by
  unfold Lazy.cacheNextState
  simp only [runOn_bind, runOn_get, runOn_modify, runOn_modifyGet]
  split
  · rename_i hs
    have hS : cnsSaving dfa current u c = true := hs
    simp only [runOn_bind, runOn_lift]
    split
    · rename_i a c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, ↓reduceIte] at h'; exact h')
      obtain ⟨h3, rfl⟩ := Prod.mk.inj h2
      obtain rfl := Except.ok.inj h3
      simp only [cnsFin, hS, ↓reduceIte]
      clear heq h h2 h3
      rcases c' with ⟨t, s', st, m, sp, sv, mu, cc, bs, pr, sc, mi⟩
      cases sv <;> rfl
    · rename_i e' c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, ↓reduceIte] at h'; exact h')
      cases h2
  · rename_i hs
    have hS : ¬ cnsSaving dfa current u c = true := hs
    simp only [runOn_bind, runOn_lift]
    split
    · rename_i a c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, Bool.false_eq_true, ↓reduceIte] at h'; exact h')
      obtain ⟨h3, rfl⟩ := Prod.mk.inj h2
      obtain rfl := Except.ok.inj h3
      simp only [cnsFin, hS, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rename_i e' c' heq
      have h2 := heq.symm.trans (by have h' := h; simp only [cnsC3, hS, Bool.false_eq_true, ↓reduceIte] at h'; exact h')
      cases h2

theorem stride_pos' (dfa : DFA) : 0 < dfa.stride := by
  have e : dfa.stride = 2 ^ dfa.stride2 := by
    show 1 <<< dfa.stride2 = _; rw [Nat.shiftLeft_eq]; omega
  rw [e]; exact Nat.two_pow_pos _

/-- Two offsets `i * stride + cls` with `cls < stride` are equal only for the same row and class. -/
theorem idx_inj (s i r a b : Nat) (hs : 0 < s) (ha : a < s) (hb : b < s) (h : i * s + a = r * s + b) :
    i = r ∧ a = b := by
  have h1 : (i * s + a) / s = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (r * s + b) / s = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hir : i = r := by rw [← h1, ← h2, h]
  subst hir
  exact ⟨rfl, by omega⟩

/-- The cache after `cacheNextState` wrote the transition `j` for `u` in row `cur'`. -/
theorem Cache.Ok.write (dfa : DFA) (hdfa : dfa.Wf) (u : Util.Alphabet.Unit)
    (hu : dfa.classes.getByUnit u < dfa.classes.alphabetLen)
    (hq : ∀ b, u = .u8 b → dfa.quitset.contains b = false)
    (he : ∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1)
    (c4 : Cache) (hc4 : Cache.Ok dfa c4) (cur' j : LazyStateID) (hcur' : Cache.IdOk dfa c4 cur')
    (hrow : 3 ≤ cur'.asUsizeUntagged / dfa.stride) (hj : Cache.IdOk dfa c4 j) (hjq : j.isQuit = false)
    (hjs : dfa.getCachedState c4 j =
      succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c4 cur') u)
    (sv : StateSaver) (hsv : ∀ id st, sv = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead) :
    Cache.Ok dfa
      { c4 with stateSaver := sv, trans := c4.trans.set! (cur'.asUsizeUntagged + dfa.classes.getByUnit u) j } := by
  obtain ⟨hcov, hbd, hstr, h2, h257, -⟩ := hdfa.facts
  have hpos := stride_pos' dfa
  obtain ⟨hmod, hrlt, -⟩ := hcur'
  have hcm : cur'.asUsizeUntagged = (cur'.asUsizeUntagged / dfa.stride) * dfa.stride := by
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  obtain ⟨row, hrowdef⟩ : ∃ row, row = cur'.asUsizeUntagged / dfa.stride := ⟨_, rfl⟩
  rw [← hrowdef] at hcm hrow hrlt
  obtain ⟨hshape1, hshape2, hshape3, hshape4⟩ := hc4.shape
  generalize hcls0 : dfa.classes.getByUnit u = cls0 at hu ⊢
  have hidx : cur'.asUsizeUntagged + cls0 = row * dfa.stride + cls0 := by rw [← hcm]
  have hidxlt : row * dfa.stride + cls0 < c4.trans.size := by
    have : (row + 1) * dfa.stride ≤ c4.states.size * dfa.stride := Nat.mul_le_mul_right _ hrlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hT : ∀ k, (c4.trans.set! (cur'.asUsizeUntagged + cls0) j)[k]! =
      if k = row * dfa.stride + cls0 then j else c4.trans[k]! := by
    intro k
    rw [getElem!_set!', hidx]
    by_cases hk : k = row * dfa.stride + cls0
    · subst hk; simp [hidxlt]
    · simp [Ne.symm hk, hk]
  have hr3 : 3 * dfa.stride ≤ row * dfa.stride := Nat.mul_le_mul_right _ hrow
  have hbd' : ∀ b : UInt8, (dfa.classes.get b).toNat < dfa.stride := fun b => by have := hbd b; omega
  have hmono : ∀ x, Cache.IdOk dfa c4 x → Cache.IdOk dfa
      { c4 with stateSaver := sv, trans := c4.trans.set! (cur'.asUsizeUntagged + cls0) j } x :=
    fun x hx => Cache.IdOk_mono dfa c4 _ x hx (Nat.le_refl _) (fun _ _ => rfl)
  refine
    { shape := ⟨?_, hshape2, hshape3, hshape4⟩
      sentinels := ⟨hc4.sentinels.1, hc4.sentinels.2.1, hc4.sentinels.2.2.1, ?_⟩
      states_ok := hc4.states_ok
      map_sound := ?_
      dead_mapped := hc4.dead_mapped
      trans_ok := ?_
      quit_ok := ?_
      starts_ok := ?_
      sparses_ok := hc4.sparses_ok
      saver_ok := hsv
      rows_ne_dead := hc4.rows_ne_dead
      pad := ?_ }
  · show (c4.trans.set! _ j).size = _
    rw [Array.size_set!]; exact hshape1
  · intro cls hcls
    obtain ⟨-, -, -, h⟩ := hc4.sentinels
    obtain ⟨a1, a2, a3⟩ := h cls hcls
    show (c4.trans.set! _ j)[cls]! = _ ∧ (c4.trans.set! _ j)[dfa.stride + cls]! = _ ∧
      (c4.trans.set! _ j)[2 * dfa.stride + cls]! = _
    rw [hT, hT, hT, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨a1, a2, a3⟩
  · intro s j' h
    obtain ⟨h1, h2⟩ := hc4.map_sound s j' h
    exact ⟨hmono _ h1, h2⟩
  · intro i hi3 hilt cls hcls
    show ((c4.trans.set! _ j)[i * dfa.stride + cls]! = _) ∨ _
    by_cases hk : i * dfa.stride + cls = row * dfa.stride + cls0
    · obtain ⟨rfl, rfl⟩ := idx_inj dfa.stride i row cls cls0 hpos (by omega) (by omega) hk
      right; right
      rw [hT, if_pos rfl]
      refine ⟨hjq, hmono _ hj, u, hcls0, hq, he, ?_⟩
      show dfa.getCachedState c4 j = _
      rw [hjs, getCachedState_eq, ← hrowdef]
    · have := hc4.trans_ok i hi3 hilt cls hcls
      rw [hT, if_neg hk]
      rcases this with h | h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, hmono _ h2, h3⟩)
  · intro i hi3 hilt b hb
    show (c4.trans.set! _ j)[i * dfa.stride + (dfa.classes.get b).toNat]! = _
    rw [hT]
    by_cases hk : i * dfa.stride + (dfa.classes.get b).toNat = row * dfa.stride + cls0
    · exfalso
      obtain ⟨-, hcb⟩ := idx_inj dfa.stride i row _ cls0 hpos (hbd' b) (by omega) hk
      cases u with
      | u8 b' =>
        have h1 := hq b' rfl
        have h2 : (dfa.classes.get b').toNat = (dfa.classes.get b).toNat := by
          rw [← getByUnit_u8, hcls0, hcb]
        have h3 := byteClassesFromNfa_quit dfa.config dfa.nfa dfa.quitset b' b (by
          rw [← hdfa.2.2.2.1]; exact UInt8.toNat_inj.mp h2)
        rw [h1, hb] at h3; cases h3
      | eoi s' =>
        have h1 := he s' rfl
        have h2 : s'.toNat = cls0 := hcls0
        have := hbd b
        omega
    · rw [if_neg hk]; exact hc4.quit_ok i hi3 hilt b hb
  · obtain ⟨s1, s2, s3⟩ := hc4.starts_ok
    exact ⟨fun j' hj' => (s1 j' hj').imp_right (hmono _), s2, s3⟩
  · intro i hi cls hc1 hc2
    show (c4.trans.set! _ j)[i * dfa.stride + cls]! = _
    rw [hT, if_neg]
    · exact hc4.pad i hi cls hc1 hc2
    · intro hk
      obtain ⟨-, h⟩ := idx_inj dfa.stride i row cls cls0 hpos hc2 (by omega) hk
      omega

/-- Where `cacheNextState` reads `current`'s ID back from: the saver after the call when it saved, else `current`. -/
def cnsCur (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c c4 : Cache) : LazyStateID :=
  if cnsSaving dfa current u c then svId c4.stateSaver else current

theorem cnsFin_eq (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (j : LazyStateID) (c4 : Cache) :
    cnsFin dfa current u c j c4 = { c4 with
      stateSaver := if cnsSaving dfa current u c then StateSaver.none else c4.stateSaver,
      trans := c4.trans.set! ((cnsCur dfa current u c c4).asUsizeUntagged + dfa.classes.getByUnit u) j } := by
  unfold cnsFin cnsCur
  split <;> rfl

theorem cnsC3_states (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) :
    (cnsC3 dfa current u c).states = c.states := by
  unfold cnsC3; split <;> rfl

theorem cnsC3_progress (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) :
    (cnsC3 dfa current u c).progress = c.progress := by
  unfold cnsC3; split <;> rfl

theorem asBytes_size (b : StateBuilderNFA) : b.asBytes.size = b.toState.memoryUsage := rfl

theorem IdOk_of_states (dfa : DFA) (c c' : Cache) (h : c.states = c'.states) (j : LazyStateID)
    (hj : Cache.IdOk dfa c j) : Cache.IdOk dfa c' j :=
  Cache.IdOk_mono dfa c c' j hj (by rw [h]; exact Nat.le_refl _) (fun i _ => by rw [h])

theorem gcs_of_states (dfa : DFA) (c c' : Cache) (h : c.states = c'.states) (j : LazyStateID) :
    dfa.getCachedState c j = dfa.getCachedState c' j := by
  rw [getCachedState_eq, getCachedState_eq, h]

/-- The ID `cacheNextState` writes the transition under names `current`'s state in the cache after `addBuilderState`,
and is not in a sentinel row. -/
theorem cns_cur (dfa : DFA) (hdfa : dfa.Wf) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache)
    (hcur : Cache.IdOk dfa c current ∧ 3 ≤ current.asUsizeUntagged / dfa.stride)
    (hSne : dfa.getCachedState c current ≠ State.dead)
    (hb : (cnsB dfa current u c).1.toState.Ok dfa.nfa) (hc3 : Cache.Ok dfa (cnsC3 dfa current u c))
    (j : LazyStateID) (c4 : Cache)
    (hR : (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) = (.ok j, c4))
    (hc4 : Cache.Ok dfa c4) :
    Cache.IdOk dfa c4 (cnsCur dfa current u c c4) ∧ 3 ≤ (cnsCur dfa current u c c4).asUsizeUntagged / dfa.stride ∧
      dfa.getCachedState c4 (cnsCur dfa current u c c4) = dfa.getCachedState c current := by
  obtain ⟨hid1, hrow⟩ := hcur
  have hst3 := cnsC3_states dfa current u c
  have hid3 : Cache.IdOk dfa (cnsC3 dfa current u c) current := IdOk_of_states dfa c _ hst3.symm _ hid1
  have hg3 : dfa.getCachedState (cnsC3 dfa current u c) current = dfa.getCachedState c current :=
    (gcs_of_states dfa c _ hst3.symm _).symm
  obtain ⟨hF, hnc⟩ := Lazy.addBuilderState_frame dfa (cnsB dfa current u c).1 id (cnsC3 dfa current u c) hdfa hc3 hb
    (fun _ => Or.inl rfl) j (by rw [hR])
  have hF' : Cache.Frame dfa (cnsC3 dfa current u c) c4 := by rw [hR] at hF; exact hF
  have hnc' := hnc
  rw [hR] at hnc'
  -- the first disjunct gives `current` back
  have key : ∀ (hsz : (cnsC3 dfa current u c).states.size ≤ c4.states.size)
      (hst : ∀ i, i < (cnsC3 dfa current u c).states.size → c4.states[i]! = (cnsC3 dfa current u c).states[i]!),
      Cache.IdOk dfa c4 current ∧ dfa.getCachedState c4 current = dfa.getCachedState c current := fun hsz hst =>
    ⟨Cache.IdOk_mono dfa _ c4 current hid3 hsz hst,
      (getCachedState_mono dfa _ c4 current hid3.2.1 hst).trans hg3⟩
  by_cases hs : cnsSaving dfa current u c = true
  · have hcn : cnsCur dfa current u c c4 = svId c4.stateSaver := by unfold cnsCur; rw [if_pos hs]
    rw [hcn]
    have hsave : (cnsC3 dfa current u c).stateSaver =
        .toSave current (dfa.getCachedState (cnsC2 dfa current u c) current) := by
      unfold cnsC3; rw [if_pos hs]
    have hg2 : dfa.getCachedState (cnsC2 dfa current u c) current = dfa.getCachedState c current := rfl
    rcases hF' with ⟨-, hsz, hst, -, hsvv⟩ | ⟨-, -, hsvv⟩
    · rw [hsvv _ _ hsave]
      obtain ⟨h1, h2⟩ := key hsz hst
      exact ⟨h1, hrow, h2⟩
    · obtain ⟨new, hsvn, hIdn, hgn, -⟩ := hsvv _ _ hsave
      rw [hsvn]
      simp only [svId]
      refine ⟨hIdn, ?_, hgn.trans hg2⟩
      refine Classical.byContradiction (fun hlt => ?_)
      have hlt' : new.asUsizeUntagged / dfa.stride < 3 := by omega
      have hd : dfa.getCachedState c4 new = State.dead := by
        rw [getCachedState_eq]
        generalize new.asUsizeUntagged / dfa.stride = r at hlt'
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with h | h | h <;> rw [h]
        · exact hc4.sentinels.1
        · exact hc4.sentinels.2.1
        · exact hc4.sentinels.2.2.1
      rw [hd, hg2] at hgn
      exact hSne hgn.symm
  · have hcn : cnsCur dfa current u c c4 = current := by unfold cnsCur; rw [if_neg hs]
    rw [hcn]
    have hs' : ¬ (!dfa.stateFitsInCache (cnsC2 dfa current u c) (cnsB dfa current u c).1.asBytes.size ||
        decide ((cnsC2 dfa current u c).trans.size ≥ LazyStateID.MAX)) = true := hs
    have hfit : dfa.stateFitsInCache (cnsC2 dfa current u c) (cnsB dfa current u c).1.asBytes.size = true := by
      revert hs'; cases dfa.stateFitsInCache (cnsC2 dfa current u c) (cnsB dfa current u c).1.asBytes.size <;> simp
    have hmax : (cnsC2 dfa current u c).trans.size ≤ LazyStateID.MAX := by
      refine Classical.byContradiction fun h => hs' ?_
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact Or.inr (by omega)
    have hc32 : cnsC3 dfa current u c = cnsC2 dfa current u c := by
      unfold cnsC3; rw [if_neg hs]
    have hcc := hnc (by rw [hc32, ← asBytes_size]; exact hfit) (by rw [hc32]; exact hmax)
    rw [hR] at hcc
    rcases hF' with ⟨-, hsz, hst, -, -⟩ | ⟨hcc2, -, -⟩
    · obtain ⟨h1, h2⟩ := key hsz hst
      exact ⟨h1, hrow, h2⟩
    · exfalso; have : c4.clearCount = (cnsC3 dfa current u c).clearCount := hcc
      omega

theorem cnsC3_fields (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) :
    (cnsC3 dfa current u c).trans = c.trans ∧ (cnsC3 dfa current u c).starts = c.starts ∧
      (cnsC3 dfa current u c).statesToId = c.statesToId := by
  unfold cnsC3; split <;> exact ⟨rfl, rfl, rfl⟩

/-- A held start-tagged ID names a state with `P`. -/
theorem held_P (dfa : DFA) (c : Cache) (hc : Cache.Ok dfa c) (P : State → Prop) (hK : Cache.StartTagged dfa c P)
    (j : LazyStateID) (hj : Cache.Held dfa c j) (hs : j.isStart = true) : P (dfa.getCachedState c j) := by
  rcases hj with h | h | ⟨s, h⟩
  · exact hK.1 j h hs
  · exact hK.2.1 j h hs
  · rw [(hc.map_sound s j h).2]; exact hK.2.2.1 s j h hs

/-- Saving `current` before `addBuilderState` keeps the start tags. -/
theorem cns_keeps_c3 (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache) (hc : Cache.Ok dfa c)
    (hheld : current.isStart = true → Cache.Held dfa c current) :
    Cache.Keeps dfa c (cnsC3 dfa current u c) := by
  intro P hK
  obtain ⟨ht, hs', hm⟩ := cnsC3_fields dfa current u c
  have hst := cnsC3_states dfa current u c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxs
    rw [ht] at hx
    rw [← gcs_of_states dfa c _ hst.symm]; exact hK.1 x hx hxs
  · intro x hx hxs
    rw [hs'] at hx
    rw [← gcs_of_states dfa c _ hst.symm]; exact hK.2.1 x hx hxs
  · intro s x hx hxs
    rw [hm] at hx
    exact hK.2.2.1 s x hx hxs
  · intro id st hsv hid
    by_cases hs : cnsSaving dfa current u c = true
    · have hsave : (cnsC3 dfa current u c).stateSaver =
          .toSave current (dfa.getCachedState (cnsC2 dfa current u c) current) := by
        unfold cnsC3; rw [if_pos hs]
      rw [hsave] at hsv
      obtain ⟨h1, h2⟩ := StateSaver.toSave.inj hsv
      rw [← h1] at hid
      rw [← h2]; exact held_P dfa c hc P hK current (hheld hid) hid
    · have hsave : (cnsC3 dfa current u c).stateSaver = c.stateSaver := by
        unfold cnsC3; rw [if_neg hs]; rfl
      rw [hsave] at hsv
      exact hK.2.2.2 id st hsv hid

theorem set!_mem {α : Type} [Inhabited α] (t : Array α) (i : Nat) (v x : α) (h : x ∈ (t.set! i v).toList) :
    x = v ∨ x ∈ t.toList := by
  obtain ⟨k, hk, rfl⟩ := mem_get_of_toList _ x h
  rw [Array.size_set!] at hk
  rw [getElem!_set!']
  by_cases hik : i = k ∧ i < t.size
  · rw [if_pos hik]; exact Or.inl rfl
  · rw [if_neg hik]; right
    rw [getElem!_pos t k hk]; simp

theorem set!_self_mem {α : Type} [Inhabited α] (t : Array α) (i : Nat) (v : α) (hi : i < t.size) :
    v ∈ (t.set! i v).toList := by
  have hlt : i < (t.set! i v).size := by rw [Array.size_set!]; exact hi
  have : (t.set! i v)[i]! = v := by rw [getElem!_set!']; simp [hi]
  generalize t.set! i v = t' at this hlt ⊢
  rw [← this, getElem!_pos _ i hlt]; simp

/-- The written transition: no new start tag but `j`'s own, which the map already gives. -/
theorem write_tagged (dfa : DFA) (c4 : Cache) (P : State → Prop) (hK : Cache.StartTagged dfa c4 P)
    (j : LazyStateID) (hjP : j.isStart = true → P (dfa.getCachedState c4 j)) (i : Nat) (sv : StateSaver)
    (hsv : sv = StateSaver.none ∨ sv = c4.stateSaver) :
    Cache.StartTagged dfa { c4 with stateSaver := sv, trans := c4.trans.set! i j } P := by
  refine ⟨?_, hK.2.1, hK.2.2.1, ?_⟩
  · intro x hx hxs
    rcases set!_mem _ _ _ _ hx with rfl | h
    · exact hjP hxs
    · exact hK.1 x h hxs
  · intro id st hs hid
    rcases hsv with rfl | rfl
    · cases hs
    · exact hK.2.2.2 id st hs hid

theorem Lazy.cacheNextState_spec (dfa : DFA) (current : LazyStateID) (u : Util.Alphabet.Unit) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hcur : Cache.IdOk dfa c current ∧ 3 ≤ current.asUsizeUntagged / dfa.stride)
    (hu : dfa.classes.getByUnit u < dfa.classes.alphabetLen)
    (hq : ∀ b, u = .u8 b → dfa.quitset.contains b = false)
    (he : ∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1)
    (hheld : current.isStart = true → Cache.Held dfa c current) :
    Cache.Pres dfa c ((Lazy.cacheNextState dfa current u).runOn c).2 ∧
      Cache.Keeps dfa c ((Lazy.cacheNextState dfa current u).runOn c).2 ∧
      ∀ j, ((Lazy.cacheNextState dfa current u).runOn c).1 = .ok j →
        Cache.IdOk dfa ((Lazy.cacheNextState dfa current u).runOn c).2 j ∧
        Cache.Held dfa ((Lazy.cacheNextState dfa current u).runOn c).2 j ∧
        dfa.getCachedState ((Lazy.cacheNextState dfa current u).runOn c).2 j =
          succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c current) u := by
  
  have hSok : (dfa.getCachedState c current).Ok dfa.nfa := by
    rw [getCachedState_eq]; exact hc.states_ok _ hcur.1.2.1
  have hSne : dfa.getCachedState c current ≠ State.dead := by
    rw [getCachedState_eq]; exact hc.rows_ne_dead _ hcur.2 hcur.1.2.1
  have hstack : ({ cap := c.stackCapacity } : Stack).items = #[] := rfl
  have hbuild : (cnsB dfa current u c).1.toState = succState dfa.nfa dfa.config.getMatchKind
      (dfa.getCachedState c current) u :=
    next_scratch dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
      hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hb : (cnsB dfa current u c).1.toState.Ok dfa.nfa := by
    rw [hbuild]; exact next_ok dfa.nfa dfa.config.getMatchKind _ u hwf hsz hSok
  have hsp := next_sparses dfa.nfa dfa.config.getMatchKind c.sparses { cap := c.stackCapacity } _ u hwf hsz hSok
    hc.sparses_ok.1 hc.sparses_ok.2 hstack
  have hc2 : Cache.Ok dfa (cnsC2 dfa current u c) := { hc with sparses_ok := hsp }
  have hc3 : Cache.Ok dfa (cnsC3 dfa current u c) := by
    unfold cnsC3
    split
    · exact Cache.Ok.setSaver hc2 _ (fun id st h => by
        obtain ⟨-, rfl⟩ := StateSaver.toSave.inj h
        exact ⟨hSok, hSne⟩)
    · exact hc2
  obtain ⟨hP, -, -, hspec⟩ := Lazy.addBuilderState_spec dfa (cnsB dfa current u c).1 id (cnsC3 dfa current u c)
    hdfa hc3 hb (fun _ => Or.inl rfl)
  obtain ⟨-, hK, -, -⟩ := Lazy.addBuilderState_spec dfa (cnsB dfa current u c).1 id (cnsC3 dfa current u c)
    hdfa hc3 hb (fun _ => Or.inl rfl)
  have hK' := hK (fun _ => rfl)
  have hKc3 := cns_keeps_c3 dfa current u c hc hheld
  rcases hR : (Lazy.addBuilderState dfa (cnsB dfa current u c).1 id).runOn (cnsC3 dfa current u c) with ⟨r, c4⟩
  rw [hR] at hP hK' hspec
  have hprog : c4.progress.isSome = c.progress.isSome := by
    have := hP.2
    rw [cnsC3_progress] at this
    exact this
  cases r with
  | error e =>
    rw [cns_err dfa current u c e c4 hR]
    exact ⟨⟨hP.1, hprog⟩, fun P h => hK' P (hKc3 P h), fun j hj => nomatch hj⟩
  | ok j =>
    have hj' := hspec j rfl
    have hI : Cache.IdOk dfa c4 j := hj'.1
    have hS4 : dfa.getCachedState c4 j = (cnsB dfa current u c).1.toState := hj'.2.1
    have hmap : c4.statesToId.get? (cnsB dfa current u c).1.toState = some j := hj'.2.2
    have hc4 : Cache.Ok dfa c4 := hP.1
    have hjtags := Lazy.cacheNextState_tags dfa current u c hdfa hwf hsz hc hcur hu hq he j
      (by rw [cns_okc dfa current u c j c4 hR])
    obtain ⟨hcI, hcrow, hcg⟩ := cns_cur dfa hdfa current u c hcur hSne hb hc3 j c4 hR hc4
    have hjs : dfa.getCachedState c4 j =
        succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c4 (cnsCur dfa current u c c4)) u := by
      rw [hS4, hbuild, hcg]
    have hsv : ∀ id st, (if cnsSaving dfa current u c then StateSaver.none else c4.stateSaver) = .toSave id st →
        st.Ok dfa.nfa ∧ st ≠ State.dead := by
      intro id st h
      by_cases hs : cnsSaving dfa current u c = true
      · rw [if_pos hs] at h; cases h
      · rw [if_neg hs] at h; exact hc4.saver_ok id st h
    have hsv' : (if cnsSaving dfa current u c then StateSaver.none else c4.stateSaver) = StateSaver.none ∨
        (if cnsSaving dfa current u c then StateSaver.none else c4.stateSaver) = c4.stateSaver := by
      by_cases hs : cnsSaving dfa current u c = true
      · rw [if_pos hs]; exact Or.inl rfl
      · rw [if_neg hs]; exact Or.inr rfl
    have hOk := Cache.Ok.write dfa hdfa u hu hq he c4 hc4 _ j hcI hcrow hI hjtags.2 hjs _ hsv
    obtain ⟨-, -, hstr, -⟩ := hdfa.facts
    have hidx : (cnsCur dfa current u c c4).asUsizeUntagged + dfa.classes.getByUnit u < c4.trans.size := by
      have h1 := hcI.1
      have h2 := hcI.2.1
      have h3 := hc4.shape.1
      have hcm : (cnsCur dfa current u c c4).asUsizeUntagged =
          ((cnsCur dfa current u c c4).asUsizeUntagged / dfa.stride) * dfa.stride :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)).symm
      generalize (cnsCur dfa current u c c4).asUsizeUntagged / dfa.stride = row at hcm h2
      have : (row + 1) * dfa.stride ≤ c4.states.size * dfa.stride := Nat.mul_le_mul_right _ h2
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [cns_okc dfa current u c j c4 hR, cnsFin_eq]
    refine ⟨⟨hOk, hprog⟩, ?_, ?_⟩
    · intro P hPt
      refine write_tagged dfa c4 P (hK' P (hKc3 P hPt)) j ?_ _ _ hsv'
      intro hjs'
      rw [hS4]
      exact (hK' P (hKc3 P hPt)).2.2.1 _ j hmap hjs'
    · intro j' hj'
      have hjj : j = j' := Except.ok.inj hj'
      subst hjj
      refine ⟨IdOk_of_states dfa c4 _ rfl j hI, Or.inl ?_, ?_⟩
      · exact set!_self_mem _ _ _ hidx
      · show dfa.getCachedState c4 j = _
        rw [hS4, hbuild]

/-- info: 'Leangrep.RegexAutomata.Hybrid.Lazy.cacheNextState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lazy.cacheNextState_spec

theorem quitId_idOk (dfa : DFA) (hdfa : dfa.Wf) (c : Cache) (hc : Cache.Ok dfa c) :
    Cache.IdOk dfa c dfa.quitId := by
  have hst := quitId_untagged dfa hdfa
  have hpos : 0 < dfa.stride := stride_pos' dfa
  have h2 : dfa.quitId.asUsizeUntagged / dfa.stride = 2 := by
    rw [hst]; exact Nat.mul_div_cancel _ hpos
  have hget : dfa.getCachedState c dfa.quitId = State.dead := by
    rw [getCachedState_eq, h2]; exact hc.sentinels.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hm, hd, hu⟩ := sentinel_tags dfa hdfa
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst]; exact Nat.mul_mod_left _ _
  · rw [h2]; have := hc.shape.2.1; omega
  · rw [hget, hm, dead_isMatch]
  · intro h; rw [hu] at h; cases h
  · intro h; rw [hd] at h; cases h
  · intro _; rfl
  · intro _; right; right; exact isQuit_toQuit _

theorem getElem!_mem' {α} [Inhabited α] (a : Array α) (k : Nat) (hk : k < a.size) : a[k]! ∈ a.toList := by
  rw [getElem!_pos a k hk]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hk)

theorem ns_entry (dfa : DFA) (sid : LazyStateID) (c : Cache) (cls : Nat) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride) (hcls : cls < dfa.classes.alphabetLen)
    (hk : (c.trans[sid.asUsizeUntagged + cls]!).isUnknown = false) :
    Cache.IdOk dfa c (c.trans[sid.asUsizeUntagged + cls]!) ∧ Cache.Held dfa c (c.trans[sid.asUsizeUntagged + cls]!) ∧
      ((c.trans[sid.asUsizeUntagged + cls]! = dfa.quitId ∧
          ∃ b0 : UInt8, dfa.quitset.contains b0 = true ∧ (dfa.classes.get b0).toNat = cls) ∨
        ((c.trans[sid.asUsizeUntagged + cls]!).isQuit = false ∧
          ∃ u : Util.Alphabet.Unit, dfa.classes.getByUnit u = cls ∧
            (∀ b, u = .u8 b → dfa.quitset.contains b = false) ∧
            (∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1) ∧
            dfa.getCachedState c (c.trans[sid.asUsizeUntagged + cls]!) =
              succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) u)) := by
  obtain ⟨⟨hmod, hlt, -⟩, hi3⟩ := hsid
  have hsh := hc.shape
  have hle := hdfa.facts.2.2.1
  have hmul : sid.asUsizeUntagged = sid.asUsizeUntagged / dfa.stride * dfa.stride :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hidx : sid.asUsizeUntagged + cls < c.trans.size := by
    have : (sid.asUsizeUntagged / dfa.stride + 1) * dfa.stride ≤ c.states.size * dfa.stride :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [hsh.1]
    omega
  have hmem := getElem!_mem' c.trans _ hidx
  have hrow : c.states[sid.asUsizeUntagged / dfa.stride]! = dfa.getCachedState c sid := (getCachedState_eq dfa c sid).symm
  have key := hc.trans_ok (sid.asUsizeUntagged / dfa.stride) hi3 hlt cls hcls
  rw [← hmul] at key
  rcases key with h | ⟨h, b0, hb0, hcl⟩ | ⟨h1, h2, u, hu, hq, he, hs⟩
  · rw [h] at hk; simp [DFA.unknownId] at hk
  · refine ⟨?_, Or.inl hmem, Or.inl ⟨h, b0, hb0, hcl⟩⟩
    rw [h]; exact quitId_idOk dfa hdfa c hc
  · refine ⟨h2, Or.inl hmem, Or.inr ⟨h1, u, hu, hq, he, ?_⟩⟩
    rw [hs, hrow]

theorem nextState_run (dfa : DFA) (sid : LazyStateID) (b : UInt8) (c : Cache) :
    (dfa.nextState sid b).runOn c =
      if (!(c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown) = true then
        (.ok (c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!), c)
      else (Lazy.cacheNextState dfa sid (.u8 b)).runOn c := by
  unfold DFA.nextState LazyM.runOn
  simp only [Id.run, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, StateT.get, StateT.run, pure, ExceptT.pure, get, getThe,
    MonadStateOf.get, Functor.map, StateT.map]
  split <;> rfl

theorem nextEoiState_run (dfa : DFA) (sid : LazyStateID) (c : Cache) :
    (dfa.nextEoiState sid).runOn c =
      if (!(c.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!).isUnknown) = true then
        (.ok (c.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!), c)
      else (Lazy.cacheNextState dfa sid dfa.classes.eoi).runOn c := by
  unfold DFA.nextEoiState LazyM.runOn
  simp only [Id.run, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, StateT.get, StateT.run, pure, ExceptT.pure, get, getThe,
    MonadStateOf.get, Functor.map, StateT.map]
  split <;> rfl

theorem classes_quit (dfa : DFA) (hdfa : dfa.Wf) (a b : UInt8) (h : dfa.classes.get a = dfa.classes.get b) :
    dfa.quitset.contains a = dfa.quitset.contains b := by
  have hcl := hdfa.2.2.2.1
  rw [hcl] at h
  exact byteClassesFromNfa_quit _ _ _ a b h

theorem ns_quit (dfa : DFA) (sid : LazyStateID) (c : Cache) (b : UInt8) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride) (hb : dfa.quitset.contains b = true) :
    c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]! = dfa.quitId := by
  obtain ⟨⟨hmod, hlt, -⟩, hi3⟩ := hsid
  have hmul : sid.asUsizeUntagged = sid.asUsizeUntagged / dfa.stride * dfa.stride :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have key := hc.quit_ok (sid.asUsizeUntagged / dfa.stride) hi3 hlt b hb
  rw [← hmul] at key
  exact key

theorem DFA.nextState_spec (dfa : DFA) (sid : LazyStateID) (b : UInt8) (c : Cache) (hdfa : dfa.Wf)
    (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride)
    (hheld : sid.isStart = true → Cache.Held dfa c sid) :
    Cache.Pres dfa c ((dfa.nextState sid b).runOn c).2 ∧ Cache.Keeps dfa c ((dfa.nextState sid b).runOn c).2 ∧
      ∀ j, ((dfa.nextState sid b).runOn c).1 = .ok j →
        Cache.IdOk dfa ((dfa.nextState sid b).runOn c).2 j ∧
        Cache.Held dfa ((dfa.nextState sid b).runOn c).2 j ∧
        (dfa.quitset.contains b = true → j.isQuit = true) ∧
        (dfa.quitset.contains b = false → j.isQuit = false ∧ j.isUnknown = false ∧
          ∃ b' : UInt8, dfa.classes.get b' = dfa.classes.get b ∧ dfa.quitset.contains b' = false ∧
            dfa.getCachedState ((dfa.nextState sid b).runOn c).2 j =
              succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) (.u8 b')) := by
  obtain ⟨-, hbd, -, h2, h257, -⟩ := hdfa.facts
  have hcls : (dfa.classes.get b).toNat < dfa.classes.alphabetLen := by have := hbd b; omega
  rw [nextState_run]
  by_cases hk : (c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown = false
  · have hk' : (!(c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown) = true := by simp [hk]
    rw [if_pos hk']
    obtain ⟨hI, hH, hcase⟩ := ns_entry dfa sid c _ hdfa hc hsid hcls hk
    refine ⟨⟨hc, rfl⟩, fun P h => h, ?_⟩
    intro j hj
    obtain rfl := Except.ok.inj hj
    dsimp only
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hqu⟩ := sentinel_tags dfa hdfa
    refine ⟨hI, hH, ?_, ?_⟩
    · intro hqb
      rw [ns_quit dfa sid c b hc hsid hqb]
      exact isQuit_toQuit _
    · intro hqb
      refine ⟨?_, hk, ?_⟩
      · rcases hcase with ⟨-, b0, hb0, hcl⟩ | ⟨hq, -⟩
        · have := classes_quit dfa hdfa b0 b (UInt8.toNat_inj.mp hcl)
          rw [hb0, hqb] at this; cases this
        · exact hq
      · rcases hcase with ⟨-, b0, hb0, hcl⟩ | ⟨-, u, hu, hq, he, hs⟩
        · have := classes_quit dfa hdfa b0 b (UInt8.toNat_inj.mp hcl)
          rw [hb0, hqb] at this; cases this
        · cases u with
          | u8 b' =>
            rw [getByUnit_u8] at hu
            exact ⟨b', UInt8.toNat_inj.mp hu, hq b' rfl, hs⟩
          | eoi s =>
            have := he s rfl
            have h3 := hbd b
            have hu' : s.toNat = (dfa.classes.get b).toNat := hu
            omega
  · have hk0 : (c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown = true := by simpa using hk
    have hk' : ¬ (!(c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown) = true := by simp [hk0]
    rw [if_neg hk']
    have hqb : dfa.quitset.contains b = false := by
      cases hq : dfa.quitset.contains b
      · rfl
      · rw [ns_quit dfa sid c b hc hsid hq] at hk0
        rw [(sentinel_tags dfa hdfa).2.2.2.2.2.2.2.2.2.2] at hk0; cases hk0
    have hu : dfa.classes.getByUnit (.u8 b) < dfa.classes.alphabetLen := by rw [getByUnit_u8]; exact hcls
    have hq : ∀ b', Util.Alphabet.Unit.u8 b = .u8 b' → dfa.quitset.contains b' = false := by
      intro b' h; cases h; exact hqb
    have he : ∀ s, Util.Alphabet.Unit.u8 b = .eoi s → s.toNat = dfa.classes.alphabetLen - 1 := by
      intro s h; cases h
    obtain ⟨hP, hK, hR⟩ := Lazy.cacheNextState_spec dfa sid (.u8 b) c hdfa hwf hsz hc hsid hu hq he hheld
    refine ⟨hP, hK, ?_⟩
    intro j hj
    obtain ⟨hI, hH, hS⟩ := hR j hj
    obtain ⟨htu, htq⟩ := Lazy.cacheNextState_tags dfa sid (.u8 b) c hdfa hwf hsz hc hsid hu hq he j hj
    refine ⟨hI, hH, fun (h : dfa.quitset.contains b = true) => (by rw [hqb] at h; cases h), fun _ => ⟨htq, htu, b, rfl, hqb, hS⟩⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.nextState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.nextState_spec

theorem DFA.nextEoiState_spec (dfa : DFA) (sid : LazyStateID) (c : Cache) (hdfa : dfa.Wf)
    (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride)
    (hheld : sid.isStart = true → Cache.Held dfa c sid) :
    Cache.Pres dfa c ((dfa.nextEoiState sid).runOn c).2 ∧ Cache.Keeps dfa c ((dfa.nextEoiState sid).runOn c).2 ∧
      ∀ j, ((dfa.nextEoiState sid).runOn c).1 = .ok j →
        Cache.IdOk dfa ((dfa.nextEoiState sid).runOn c).2 j ∧
        Cache.Held dfa ((dfa.nextEoiState sid).runOn c).2 j ∧
        dfa.getCachedState ((dfa.nextEoiState sid).runOn c).2 j =
          succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) (.eoi 0) := by
  obtain ⟨-, hbd, -, h2, h257, -⟩ := hdfa.facts
  have hasz : dfa.classes.eoi.asUsize = dfa.classes.alphabetLen - 1 := eoi_get _ h257
  have hcls : dfa.classes.alphabetLen - 1 < dfa.classes.alphabetLen := by omega
  rw [nextEoiState_run, hasz]
  by_cases hk : (c.trans[sid.asUsizeUntagged + (dfa.classes.alphabetLen - 1)]!).isUnknown = false
  · have hk' : (!(c.trans[sid.asUsizeUntagged + (dfa.classes.alphabetLen - 1)]!).isUnknown) = true := by simp [hk]
    rw [if_pos hk']
    obtain ⟨hI, hH, hcase⟩ := ns_entry dfa sid c _ hdfa hc hsid hcls hk
    refine ⟨⟨hc, rfl⟩, fun P h => h, ?_⟩
    intro j hj
    obtain rfl := Except.ok.inj hj
    dsimp only
    refine ⟨hI, hH, ?_⟩
    rcases hcase with ⟨-, b0, -, hcl⟩ | ⟨-, u, hu, -, -, hs⟩
    · have := hbd b0; omega
    · cases u with
      | u8 b' =>
        rw [getByUnit_u8] at hu
        have := hbd b'; omega
      | eoi s => rw [hs]; exact next_eoi _ _ _ _
  · have hk0 : (c.trans[sid.asUsizeUntagged + (dfa.classes.alphabetLen - 1)]!).isUnknown = true := by simpa using hk
    have hk' : ¬ (!(c.trans[sid.asUsizeUntagged + (dfa.classes.alphabetLen - 1)]!).isUnknown) = true := by simp [hk0]
    rw [if_neg hk']
    have hu : dfa.classes.getByUnit dfa.classes.eoi < dfa.classes.alphabetLen := by rw [eoi_get _ h257]; exact hcls
    have hq : ∀ b', dfa.classes.eoi = Util.Alphabet.Unit.u8 b' → dfa.quitset.contains b' = false := by
      intro b' h; cases h
    have he : ∀ s, dfa.classes.eoi = Util.Alphabet.Unit.eoi s → s.toNat = dfa.classes.alphabetLen - 1 := by
      intro s h
      have h' : dfa.classes.eoi.asUsize = s.toNat := congrArg Util.Alphabet.Unit.asUsize h
      omega
    obtain ⟨hP, hK, hR⟩ := Lazy.cacheNextState_spec dfa sid dfa.classes.eoi c hdfa hwf hsz hc hsid hu hq he hheld
    refine ⟨hP, hK, ?_⟩
    intro j hj
    obtain ⟨hI, hH, hS⟩ := hR j hj
    refine ⟨hI, hH, ?_⟩
    rw [hS]
    exact next_eoi _ _ _ _

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.nextEoiState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.nextEoiState_spec

/-! ## P20.17g2f (session 416): `DFA.startState_spec`: the start state of a configuration is in the cache -/

theorem runOn_adapt {ε ε' α} (f : ε → ε') (x : LazyM ε α) (c : Cache) :
    LazyM.runOn (ExceptT.adapt f x : LazyM ε' α) c =
      (match (x.runOn c).1 with | Except.ok a => Except.ok a | Except.error e => Except.error (f e), (x.runOn c).2) := by
  unfold LazyM.runOn ExceptT.adapt
  simp only [Id.run, ExceptT.run, ExceptT.mk]
  show (Except.mapError f <$> x.run).run c = _
  rw [StateT.run_map]
  rcases hh : x.run.run c with ⟨r, c'⟩
  have h1 : StateT.run x c = (r, c') := hh
  rw [h1]
  cases r <;> rfl

/-- The cache `cacheStartOne` hands to `addBuilderState`. -/
def csoC2 (dfa : DFA) (nfaStartId : StateID) (start : Start) (c : Cache) : Cache :=
  { c with sparses := { c.sparses with set1 := (startBuilder dfa.nfa nfaStartId start { cap := c.stackCapacity } c.sparses.set1).2.2 },
           stackCapacity := (startBuilder dfa.nfa nfaStartId start { cap := c.stackCapacity } c.sparses.set1).2.1.cap }

theorem cso_run (dfa : DFA) (nfaStartId : StateID) (start : Start) (c : Cache) :
    (Lazy.cacheStartOne dfa nfaStartId start).runOn c =
      (Lazy.addBuilderState dfa (startBuilder dfa.nfa nfaStartId start { cap := c.stackCapacity } c.sparses.set1).1
        (fun id => if dfa.config.getSpecializeStartStates then id.toStart else id)).runOn (csoC2 dfa nfaStartId start c) := by
  unfold Lazy.cacheStartOne
  simp only [runOn_bind, runOn_get, runOn_modify, runOn_modifyGet]
  rfl

/-- The index `setStartState` writes. -/
def startIdx (anch : Anchored) (start : Start) : Nat :=
  match anch with | .yes => Start.len + start.asUsize | _ => start.asUsize

theorem csg_run (dfa : DFA) (anch : Anchored) (hanch : anch = .no ∨ anch = .yes) (start : Start) (c : Cache) :
    (Lazy.cacheStartGroup dfa anch start).runOn c =
      match (Lazy.cacheStartOne dfa (dfa.startIdOf anch) start).runOn c with
      | (.ok j, c3) => (.ok j, { c3 with starts := c3.starts.set! (startIdx anch start) j })
      | (.error e, c3) => (.error (.cache e), c3) := by
  rcases hanch with rfl | rfl
  all_goals
    unfold Lazy.cacheStartGroup DFA.startIdOf
    simp only [runOn_bind, runOn_pure, runOn_adapt, runOn_lift]
    rcases hh : (Lazy.cacheStartOne dfa _ start).runOn c with ⟨r, c3⟩
    cases r <;> rfl

/-- The start table's entry `startState` reads. -/
def ssEntry (anch : Anchored) (start : Start) (c : Cache) : LazyStateID :=
  match anch with | .yes => c.starts[Start.len + start.asUsize]! | _ => c.starts[start.asUsize]!

/-- What `startState` does once the `Start` is known. -/
def ssCore (dfa : DFA) (anch : Anchored) (start : Start) (c : Cache) : Except StartError LazyStateID × Cache :=
  if (!(ssEntry anch start c).isUnknown) = true then (.ok (ssEntry anch start c), c)
  else (Lazy.cacheStartGroup dfa anch start).runOn c

theorem runOn_liftExcept {ε α} (e : Except ε α) (c : Cache) : (liftM e : LazyM ε α).runOn c = (e, c) := by
  cases e <;> rfl

theorem ite_runOn {ε α} (b : Bool) (x y : LazyM ε α) (c : Cache) :
    (if b = true then x else y).runOn c = if b = true then x.runOn c else y.runOn c := by
  cases b <;> rfl

theorem ss_run (dfa : DFA) (config : Util.Start.Config) (c : Cache)
    (hanch : config.anchored = .no ∨ config.anchored = .yes) :
    (dfa.startState config).runOn c =
      match config.lookBehind with
      | none => ssCore dfa config.anchored Start.text c
      | some byte =>
        if (!dfa.quitset.isEmpty && dfa.quitset.contains byte) = true then (.error (.quit byte), c)
        else ssCore dfa config.anchored (dfa.startMap.get byte) c := by
  have hlb : config.getLookBehind = config.lookBehind := rfl
  have hA : config.getAnchored = config.anchored := rfl
  rcases hanch with h | h <;>
  · unfold DFA.startState
    rw [hlb, hA, h]
    cases config.lookBehind with
    | none =>
      simp only [runOn_bind, runOn_pure, runOn_get, DFA.getCachedStartId, runOn_liftExcept, ssCore, ssEntry, ite_runOn]
      rfl
    | some byte =>
      by_cases hq : (!dfa.quitset.isEmpty && dfa.quitset.contains byte) = true
      · simp only [hq, ite_true, runOn_bind, runOn_throw]
      · simp only [hq, runOn_bind, runOn_pure, runOn_get, DFA.getCachedStartId, runOn_liftExcept, ssCore, ssEntry, ite_runOn]
        rfl

theorem ssEntry_eq (anch : Anchored) (start : Start) (c : Cache) : ssEntry anch start c = c.starts[startIdx anch start]! := by
  cases anch <;> rfl

theorem fromUsize_asUsize (start : Start) : Start.fromUsize start.asUsize = some start := by cases start <;> rfl
theorem asUsize_lt (start : Start) : start.asUsize < Start.len := by cases start <;> decide

theorem Cache.Ok.setStart (dfa : DFA) (c3 : Cache) (hc3 : Cache.Ok dfa c3) (anch : Anchored)
    (hanch : anch = .no ∨ anch = .yes) (start : Start) (j : LazyStateID) (hj : Cache.IdOk dfa c3 j)
    (hjs : dfa.getCachedState c3 j = startState0 dfa.nfa (dfa.startIdOf anch) start) :
    Cache.Ok dfa { c3 with starts := c3.starts.set! (startIdx anch start) j } := by
  have hlt := asUsize_lt start
  have hsz : Start.len * 2 ≤ c3.starts.size := by
    have := hc3.shape.2.2.2; split at this <;> omega
  have hfu := fromUsize_asUsize start
  have hlen : Start.len = 6 := rfl
  refine { hc3 with shape := ?_, starts_ok := ?_ }
  · obtain ⟨h1, h2, h3, h4⟩ := hc3.shape
    refine ⟨h1, h2, h3, ?_⟩
    show (c3.starts.set! _ j).size = _
    rw [Array.size_set!]; exact h4
  · obtain ⟨s1, s2, s3⟩ := hc3.starts_ok
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases set!_mem _ _ _ _ hx with rfl | h
      · exact Or.inr (IdOk_of_states dfa c3 _ rfl _ hj)
      · exact (s1 x h).imp_right (IdOk_of_states dfa c3 _ rfl x)
    · intro i st hi hst
      show (c3.starts.set! _ j)[i]! = _ ∨ dfa.getCachedState _ (c3.starts.set! _ j)[i]! = _
      rw [getElem!_set!']
      rcases hanch with rfl | rfl
      · by_cases hh : startIdx .no start = i ∧ startIdx .no start < c3.starts.size
        · rw [if_pos hh]
          right
          change dfa.getCachedState c3 j = _
          rw [hjs]
          have : i = start.asUsize := hh.1.symm
          subst this
          rw [hfu] at hst
          cases hst
          rfl
        · rw [if_neg hh]
          rcases s2 i st hi hst with h | h
          · exact Or.inl h
          · exact Or.inr h
      · have hne : ¬ (startIdx .yes start = i ∧ startIdx .yes start < c3.starts.size) := by
          intro hh; have := hh.1; simp only [startIdx] at this; omega
        rw [if_neg hne]
        rcases s2 i st hi hst with h | h
        · exact Or.inl h
        · exact Or.inr h
    · intro i st hi hst
      show (c3.starts.set! _ j)[Start.len + i]! = _ ∨ dfa.getCachedState _ (c3.starts.set! _ j)[Start.len + i]! = _
      rw [getElem!_set!']
      rcases hanch with rfl | rfl
      · have hne : ¬ (startIdx .no start = Start.len + i ∧ startIdx .no start < c3.starts.size) := by
          intro hh; have := hh.1; simp only [startIdx] at this; omega
        rw [if_neg hne]
        rcases s3 i st hi hst with h | h
        · exact Or.inl h
        · exact Or.inr h
      · by_cases hh : startIdx .yes start = Start.len + i ∧ startIdx .yes start < c3.starts.size
        · rw [if_pos hh]
          right
          change dfa.getCachedState c3 j = _
          rw [hjs]
          have : i = start.asUsize := by have := hh.1; simp only [startIdx] at this; omega
          subst this
          rw [hfu] at hst
          cases hst
          rfl
        · rw [if_neg hh]
          rcases s3 i st hi hst with h | h
          · exact Or.inl h
          · exact Or.inr h

theorem startTagged_setStart (dfa : DFA) (c3 : Cache) (P : State → Prop) (idx : Nat) (j : LazyStateID)
    (hK : Cache.StartTagged dfa c3 P) (hjP : j.isStart = true → P (dfa.getCachedState c3 j)) :
    Cache.StartTagged dfa { c3 with starts := c3.starts.set! idx j } P := by
  refine ⟨hK.1, ?_, hK.2.2.1, hK.2.2.2⟩
  intro x hx hxs
  rcases set!_mem _ _ _ _ hx with rfl | h
  · exact hjP hxs
  · exact hK.2.1 x h hxs

theorem csg_spec (dfa : DFA) (anch : Anchored) (hanch : anch = .no ∨ anch = .yes) (start : Start) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c) :
    Cache.Pres dfa c ((Lazy.cacheStartGroup dfa anch start).runOn c).2 ∧
      (∀ P : State → Prop, (dfa.config.getSpecializeStartStates = false ∨
          ∀ st, P (startState0 dfa.nfa (dfa.startIdOf anch) st)) →
        Cache.StartTagged dfa c P → Cache.StartTagged dfa ((Lazy.cacheStartGroup dfa anch start).runOn c).2 P) ∧
      ∀ j, ((Lazy.cacheStartGroup dfa anch start).runOn c).1 = .ok j →
        Cache.IdOk dfa ((Lazy.cacheStartGroup dfa anch start).runOn c).2 j ∧
        Cache.Held dfa ((Lazy.cacheStartGroup dfa anch start).runOn c).2 j ∧
        dfa.getCachedState ((Lazy.cacheStartGroup dfa anch start).runOn c).2 j =
          startState0 dfa.nfa (dfa.startIdOf anch) start := by
  have hid : (dfa.startIdOf anch).asUsize < dfa.nfa.states.size := by
    rcases hanch with rfl | rfl
    · exact hwf.unanchored_lt
    · exact hwf.anchored_lt
  obtain ⟨hset, -, hbok, -, hbeq⟩ := startBuilder_spec dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity }
    c.sparses.set1 hwf hsz hc.sparses_ok.1 rfl hid
  have hc2 : Cache.Ok dfa (csoC2 dfa (dfa.startIdOf anch) start c) := { hc with sparses_ok := ⟨hset, hc.sparses_ok.2⟩ }
  obtain ⟨hP, hK, hT, hspec⟩ := Lazy.addBuilderState_spec dfa
    (startBuilder dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity } c.sparses.set1).1
    (fun id => if dfa.config.getSpecializeStartStates then id.toStart else id) (csoC2 dfa (dfa.startIdOf anch) start c)
    hdfa hc2 hbok (fun j => by
      cases dfa.config.getSpecializeStartStates
      · exact Or.inl rfl
      · exact Or.inr rfl)
  rw [csg_run dfa anch hanch start c, cso_run]
  rcases hR : (Lazy.addBuilderState dfa
    (startBuilder dfa.nfa (dfa.startIdOf anch) start { cap := c.stackCapacity } c.sparses.set1).1
    (fun id => if dfa.config.getSpecializeStartStates then id.toStart else id)).runOn
      (csoC2 dfa (dfa.startIdOf anch) start c) with ⟨r, c3⟩
  rw [hR] at hP hK hT hspec
  have hc3 : Cache.Ok dfa c3 := hP.1
  have hprog : c3.progress.isSome = c.progress.isSome := hP.2
  have hSt : ∀ P : State → Prop, (dfa.config.getSpecializeStartStates = false ∨
      ∀ st, P (startState0 dfa.nfa (dfa.startIdOf anch) st)) → Cache.StartTagged dfa c P →
        Cache.StartTagged dfa c3 P := by
    intro P hPd hK0
    cases hS : dfa.config.getSpecializeStartStates
    · exact hK (fun j => by simp [hS]) P hK0
    · rcases hPd with h | h
      · rw [hS] at h; cases h
      · exact hT P (by rw [hbeq]; exact h start) hK0
  cases r with
  | error e => exact ⟨⟨hc3, hprog⟩, hSt, fun j hj => nomatch hj⟩
  | ok j =>
    obtain ⟨hI, hS4, hmap⟩ := hspec j rfl
    have hjs : dfa.getCachedState c3 j = startState0 dfa.nfa (dfa.startIdOf anch) start := by rw [hS4, hbeq]
    have hOk := Cache.Ok.setStart dfa c3 hc3 anch hanch start j hI hjs
    have hidxlt : startIdx anch start < c3.starts.size := by
      have h1 : Start.len * 2 ≤ c3.starts.size := by
        have := hc3.shape.2.2.2; split at this <;> omega
      have h2 := asUsize_lt start
      have h3 : Start.len = 6 := rfl
      rcases hanch with rfl | rfl <;> simp only [startIdx] <;> omega
    refine ⟨⟨hOk, hprog⟩, ?_, ?_⟩
    · intro P hPd hK0
      have hK3 := hSt P hPd hK0
      refine startTagged_setStart dfa c3 P _ j hK3 ?_
      intro hjs'
      rw [hS4]
      exact hK3.2.2.1 _ j hmap hjs'
    · intro j' hj'
      obtain rfl := Except.ok.inj hj'
      exact ⟨IdOk_of_states dfa c3 _ rfl _ hI, Or.inr (Or.inl (set!_self_mem _ _ _ hidxlt)), hjs⟩

theorem unknownId_isUnknown (dfa : DFA) : dfa.unknownId.isUnknown = true := by
  simp [DFA.unknownId]

theorem startIdx_lt (dfa : DFA) (c : Cache) (hc : Cache.Ok dfa c) (anch : Anchored)
    (hanch : anch = .no ∨ anch = .yes) (start : Start) : startIdx anch start < c.starts.size := by
  have h1 : Start.len * 2 ≤ c.starts.size := by
    have := hc.shape.2.2.2; split at this <;> omega
  have h2 := asUsize_lt start
  have h3 : Start.len = 6 := rfl
  rcases hanch with rfl | rfl <;> simp only [startIdx] <;> omega

theorem ssCore_spec (dfa : DFA) (anch : Anchored) (hanch : anch = .no ∨ anch = .yes) (start : Start) (c : Cache)
    (hdfa : dfa.Wf) (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c) :
    Cache.Pres dfa c (ssCore dfa anch start c).2 ∧
      (∀ P : State → Prop, (dfa.config.getSpecializeStartStates = false ∨
          ∀ st, P (startState0 dfa.nfa (dfa.startIdOf anch) st)) →
        Cache.StartTagged dfa c P → Cache.StartTagged dfa (ssCore dfa anch start c).2 P) ∧
      ∀ j, (ssCore dfa anch start c).1 = .ok j →
        Cache.IdOk dfa (ssCore dfa anch start c).2 j ∧ Cache.Held dfa (ssCore dfa anch start c).2 j ∧
        dfa.getCachedState (ssCore dfa anch start c).2 j = startState0 dfa.nfa (dfa.startIdOf anch) start := by
  unfold ssCore
  by_cases hk : (!(ssEntry anch start c).isUnknown) = true
  · rw [if_pos hk]
    refine ⟨⟨hc, rfl⟩, fun P _ h => h, ?_⟩
    intro j hj
    obtain rfl := Except.ok.inj hj
    have hlt := startIdx_lt dfa c hc anch hanch start
    have hmem : ssEntry anch start c ∈ c.starts.toList := by
      rw [ssEntry_eq]; exact getElem!_mem' c.starts _ hlt
    have hnu : (ssEntry anch start c) ≠ dfa.unknownId := by
      intro h
      rw [h, unknownId_isUnknown] at hk
      cases hk
    refine ⟨?_, Or.inr (Or.inl hmem), ?_⟩
    · rcases hc.starts_ok.1 _ hmem with h | h
      · exact absurd h hnu
      · exact h
    · obtain ⟨-, s2, s3⟩ := hc.starts_ok
      rcases hanch with rfl | rfl
      · rcases s2 start.asUsize start (asUsize_lt start) (fromUsize_asUsize start) with h | h
        · exact absurd h hnu
        · exact h
      · rcases s3 start.asUsize start (asUsize_lt start) (fromUsize_asUsize start) with h | h
        · exact absurd h hnu
        · exact h
  · rw [if_neg hk]
    exact csg_spec dfa anch hanch start c hdfa hwf hsz hc

theorem DFA.startState_spec (dfa : DFA) (config : Util.Start.Config) (c : Cache) (hdfa : dfa.Wf)
    (hwf : dfa.nfa.WF) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) (hc : Cache.Ok dfa c)
    (hanch : config.anchored = .no ∨ config.anchored = .yes) :
    Cache.Pres dfa c ((dfa.startState config).runOn c).2 ∧
      (∀ P : State → Prop, (dfa.config.getSpecializeStartStates = false ∨
          ∀ st, P (startState0 dfa.nfa (dfa.startIdOf config.anchored) st)) →
        Cache.StartTagged dfa c P → Cache.StartTagged dfa ((dfa.startState config).runOn c).2 P) ∧
      ∀ j, ((dfa.startState config).runOn c).1 = .ok j →
        Cache.IdOk dfa ((dfa.startState config).runOn c).2 j ∧
        Cache.Held dfa ((dfa.startState config).runOn c).2 j ∧
        dfa.getCachedState ((dfa.startState config).runOn c).2 j =
          startState0 dfa.nfa (dfa.startIdOf config.anchored) (startOfLB dfa.nfa config.lookBehind) := by
  rw [ss_run dfa config c hanch]
  cases hlb : config.lookBehind with
  | none => exact ssCore_spec dfa config.anchored hanch Start.text c hdfa hwf hsz hc
  | some byte =>
    dsimp only
    by_cases hq : (!dfa.quitset.isEmpty && dfa.quitset.contains byte) = true
    · rw [if_pos hq]
      exact ⟨⟨hc, rfl⟩, fun P _ h => h, fun j hj => nomatch hj⟩
    · rw [if_neg hq]
      rw [hdfa.2.1]
      exact ssCore_spec dfa config.anchored hanch _ c hdfa hwf hsz hc

/-- info: 'Leangrep.RegexAutomata.Hybrid.DFA.startState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DFA.startState_spec

/-! ## P20.17i2 (session 417): `trans_res`: a known entry of the table is a `NextRes` -/

theorem trans_res (dfa : DFA) (c : Cache) (sid : LazyStateID) (b : UInt8) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c)
    (hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride)
    (hk : (c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]!).isUnknown = false) :
    NextRes dfa c (dfa.getCachedState c sid) b c.trans[sid.asUsizeUntagged + (dfa.classes.get b).toNat]! := by
  obtain ⟨-, hbd, -, h2, h257, -⟩ := hdfa.facts
  have hcls : (dfa.classes.get b).toNat < dfa.classes.alphabetLen := by have := hbd b; omega
  obtain ⟨hI, -, hcase⟩ := ns_entry dfa sid c _ hdfa hc hsid hcls hk
  refine ⟨hI, ?_, ?_⟩
  · intro hqb
    rw [ns_quit dfa sid c b hc hsid hqb]
    exact isQuit_toQuit _
  · intro hqb
    refine ⟨?_, hk, ?_⟩
    · rcases hcase with ⟨-, b0, hb0, hcl⟩ | ⟨hq, -⟩
      · have := classes_quit dfa hdfa b0 b (UInt8.toNat_inj.mp hcl)
        rw [hb0, hqb] at this; cases this
      · exact hq
    · rcases hcase with ⟨-, b0, hb0, hcl⟩ | ⟨-, u, hu, hq, he, hs⟩
      · have := classes_quit dfa hdfa b0 b (UInt8.toNat_inj.mp hcl)
        rw [hb0, hqb] at this; cases this
      · cases u with
        | u8 b' =>
          rw [getByUnit_u8] at hu
          exact ⟨b', UInt8.toNat_inj.mp hu, hq b' rfl, hs⟩
        | eoi s =>
          have := he s rfl
          have h3 := hbd b
          have hu' : s.toNat = (dfa.classes.get b).toNat := hu
          omega

/-- info: 'Leangrep.RegexAutomata.Hybrid.trans_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trans_res

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17i3 (session 418): `compile_matchPids` =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (PatternID)
open Leangrep.RegexAutomata.Util.Alphabet Leangrep.RegexAutomata.Util.Look Leangrep.RegexSyntax.Hir

/-- `compileStarts` for any `hpre`: the start patterns are states of the builder, there are `exprs.size` of them, and a
path from the anchored start `a` to a match state of pattern `pid` has `pid` below `exprs.size`
(`compileStarts_spec`'s proof as far as `hlangA`, from `compileStarts_decompAny` instead of the `hpre` decomposition). -/
theorem compileStarts_accAny (comp : Compiler) (exprs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false) {b0 b : Nfa.Thompson.Builder} {a u : StateID}
    (hb0 : b0.states = #[] ∧ b0.startPatterns = #[] ∧ b0.patternId = none ∧ b0.reverse = false)
    (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
    (∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size) ∧ b.startPatterns.size = exprs.size ∧
      (∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
        Builder.Accepts lm hay hs b.states a pid s e → pid.asUsize < exprs.size) := by
  obtain ⟨s0, s1, s2, pr, ca, anch, ⟨l, hs0def⟩, hanch, hpr, hca, hpatch, rfl, rfl⟩ :=
    compileStarts_decompAny comp exprs hrevc h
  obtain ⟨hb0s, hb0sp, hb0pat, hb0rev⟩ := hb0
  have hs0s : s0.states = #[] := by rw [hs0def]; exact hb0s
  have hs0rev : s0.reverse = false := by rw [hs0def]; exact hb0rev
  obtain ⟨hN1, hprse, hpr0, hrev1, hlm1, hpat1', hsp1', hnomatch, hss1, hPF, hPG, hPlast⟩ :=
    Compiler.prefix_bundle comp anch hs0s hs0rev hpr
  have hpat1 : s1.patternId = none := by rw [hpat1', hs0def]; exact hb0pat
  have hsp1 : s1.startPatterns = #[] := by rw [hsp1', hs0def]; exact hb0sp
  have hitS : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (m : BuilderM ThompsonRef)
      (a a' : Nfa.Thompson.Builder) (ra : ThompsonRef), (exprs.map comp.compilePattern)[i]? = some m → a.reverse = false →
      a.patternId = none → a.startPatterns.size = s1.startPatterns.size + i → m a = .ok (ra, a') →
      Nfa.Thompson.Builder.Accepting lm hay hs a'.states ra a.states.size a'.states.size (Compiler.startsR exprs lm hay hs i) ∧
        (∃ pid, a'.states[ra.end.asUsize]? = some (Nfa.Thompson.Builder.State.match pid)) ∧
        a.states.size ≤ a'.states.size ∧ (∀ u, u < a.states.size → a'.states[u]? = a.states[u]?) ∧
        a'.reverse = a.reverse ∧ a'.lookMatcher = a.lookMatcher ∧
        (Nfa.Thompson.Builder.SparseSorted a.states → Nfa.Thompson.Builder.SparseSorted a'.states) ∧
        (∀ (u : Nat) (st : Nfa.Thompson.Builder.State), a.states.size ≤ u → u < a'.states.size →
          a'.states[u]? = some st → ∀ n ∈ st.succs, a.states.size ≤ n.asUsize ∧ n.asUsize < a'.states.size) ∧
        a'.patternId = none ∧ a'.startPatterns.size = a.startPatterns.size + 1 ∧
        a'.startPatterns = a.startPatterns.push ra.start ∧ Compiler.pidQ a.startPatterns.size := by
    intro lm hay hs i m a a' ra hm hr hp hsz hrun
    obtain ⟨e, he, rfl⟩ : ∃ e, exprs[i]? = some e ∧ comp.compilePattern e = m := by
      simpa [Array.getElem?_map] using hm
    have hwe : e.WF := hwf e (Array.mem_toList_iff.2 (Array.mem_of_getElem? he))
    obtain ⟨-, hacc, hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz'⟩ :=
      Compiler.compilePattern_member comp lm hay hs e hwe hrevc hr hrun
    obtain ⟨-, hsp', -⟩ := Compiler.compilePattern_accepting comp lm hay hs e hwe hrevc hr hp hrun
    have hia : a.startPatterns.size = i := by rw [hsz, hsp1]; simp
    refine ⟨hacc.congr (fun pid x y => ?_), hmatch, hg, hfr, hrv, hlm, hspar, hcl, hpat', hsz', hsp',
      Compiler.compilePattern_pid comp e hp hrun⟩
    rw [hia]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨e, he, h1, h2, h3⟩
    · rintro ⟨e', he', h1, h2, h3⟩
      rw [he] at he'
      cases he'
      exact ⟨h1, h2, h3⟩
  obtain ⟨hAcc, hG2, hF2, hV2, hL2, hP2, ⟨hX0, hPat2, hSz2⟩, hid2, hmem2⟩ :=
    Compiler.Compiler.cAltIter_acceptingS default ByteArray.empty 0 (exprs.map comp.compilePattern)
      (Compiler.startsR exprs default ByteArray.empty 0) Compiler.pidQ hrev1 hpat1
      (hitS default ByteArray.empty 0) hca
  obtain ⟨X, hXca, hXrng, hXcl⟩ := hX0
  obtain ⟨hbst, hbrev, hblm⟩ := Nfa.Thompson.Builder.patch_meta hpatch
  obtain ⟨hbpat, hbsp⟩ := Nfa.Thompson.Builder.patch_fields hpatch
  have hitsz : (exprs.map comp.compilePattern).size = exprs.size := by simp
  have hNa := hAcc.start_mem
  have hbsz : b.states.size = s2.states.size := by rw [hbst, Nfa.Thompson.Builder.patchAt_size]
  have hpe : pr.end.asUsize = 0 := by rw [← hprse]; exact hpr0
  have hagr : ∀ u, u ≠ 0 → b.states[u]? = s2.states[u]? := by
    intro u hu
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, hpe, Nfa.Thompson.Builder.ifNeg (Ne.symm hu)]
  have hagP : ∀ u, u < s1.states.size → b.states[u]? = (Nfa.Thompson.Builder.patchAt s1.states pr.end ca.start)[u]? := by
    intro u hu
    rw [hbst, Nfa.Thompson.Builder.patchAt_getElem?, Nfa.Thompson.Builder.patchAt_getElem?, hF2 u hu]
  have hclP : ∀ u, u < s1.states.size → ∀ st, b.states[u]? = some st → ∀ n ∈ st.succs,
      n.asUsize < s1.states.size ∨ n = ca.start := by
    intro u hu st hst n hn
    rw [hagP u hu] at hst
    rcases (hPF default ByteArray.empty 0).closed ca.start u (Nat.zero_le _) hu st hst n hn with h | h
    · exact Or.inl h.2
    · exact Or.inr h
  have hbSz : b.startPatterns.size = exprs.size := by rw [hbsp, hSz2, hsp1, hitsz]; simp
  have hAS := fun (lm : LookMatcher) (hay : ByteArray) (hs : Nat) =>
    Compiler.Compiler.cAltIter_acceptingS lm hay hs (exprs.map comp.compilePattern) (Compiler.startsR exprs lm hay hs)
      Compiler.pidQ hrev1 hpat1 (hitS lm hay hs) hca
  have hlangA : ∀ (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
      Nfa.Thompson.Builder.Accepts lm hay hs b.states ca.start pid s e ↔
        ∃ hp : pid.asUsize < exprs.size, Matches lm hay hs exprs[pid.asUsize] s e := by
    intro lm hay hs pid s e
    rw [(hAS lm hay hs).1.sem b.states (fun u h1 h2 => hagr u (by omega)) pid s e]
    constructor
    · rintro ⟨i, hi, e', he', hpid, hpid', hm⟩
      simp only [Array.size_map] at hi
      subst hpid'
      rw [Array.getElem?_eq_getElem hi] at he'
      cases Option.some.inj he'
      exact ⟨hi, hm⟩
    · rintro ⟨hp, hm⟩
      exact ⟨pid.asUsize, by simpa using hp, exprs[pid.asUsize], Array.getElem?_eq_getElem hp,
        (Compiler.pid_roundtrip pid).symm, rfl, hm⟩
  refine ⟨?_, hbSz, fun lm hay hs pid s e hacc => ((hlangA lm hay hs pid s e).1 hacc).1⟩
  · intro x hx
    rw [hbsz]
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
    have hi1 : i < b.startPatterns.size := by simpa using hi
    have hi2 : i < exprs.size := by rw [← hbSz]; exact hi1
    obtain ⟨-, -, -, -, -, -, -, -, hmem⟩ := hAS default ByteArray.empty 0
    obtain ⟨ra, lo, hi3, hq, hlo, hA, hQ⟩ := hmem i (by rw [hitsz]; exact hi2)
    have hq' : b.startPatterns[i]? = some ra.start := by
      rw [hbsp]; simpa [hsp1] using hq
    rw [Array.getElem?_eq_getElem hi1] at hq'
    have hxe : x = ra.start := by
      rw [← hix]; simpa [Array.getElem_toList] using Option.some.inj hq'
    rw [hxe]
    have := hA.start_mem
    have := hA.hi_le
    omega

/-- info: 'Leangrep.RegexAutomata.Hybrid.compileStarts_accAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compileStarts_accAny

end Leangrep.RegexAutomata.Hybrid

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem compile_matchPids (comp : Nfa.Thompson.Compiler) (hirs : Array RegexSyntax.Hir)
    (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
    (hcomp : comp.compile hirs = .ok nfa) :
    ∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
      NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e → pid.asUsize < nfa.patternLen := by
  obtain ⟨a, u, b, hcs, hbuild⟩ := Nfa.Thompson.Compiler.compile_ok_decomp comp hirs nfa hcomp hrevc
  have hb0' : ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).states = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).startPatterns = #[] ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).patternId = none ∧
      ((Nfa.Thompson.Builder.new.clear.setUtf8 comp.config.getUtf8).setReverse false
        |>.setLookMatcher comp.config.getLookMatcher).reverse = false := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hcl, hge, hss, ha, hu, -⟩ := compileStarts_closedAny comp hirs hwf hrevc hb0' hcs
  obtain ⟨hsp, hsz', hacc⟩ := compileStarts_accAny comp hirs hwf hrevc hb0' hcs
  have hsz : b.states.size ≤ StateID.LIMIT :=
    Nfa.Thompson.Compiler.compileStarts_size comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  have hpn : b.startPatterns.size ≤ Leangrep.RegexAutomata.PatternID.LIMIT :=
    Nfa.Thompson.Compiler.compileStarts_patterns comp hirs hwf hrevc rfl (Nat.zero_le _) hcs
  obtain ⟨-, hpl, hA, -, -⟩ :=
    Nfa.Thompson.Builder.build_spec b a u nfa hbuild hcl hge hsz hpn hss ha hu hsp
  intro hay hs pid s e h
  have := hacc _ hay hs pid s e ((hA hay hs pid s e).1 h)
  rw [hpl]
  simpa [Nfa.Thompson.Builder.patternLen, hsz'] using this

/-- info: 'Leangrep.RegexAutomata.Hybrid.compile_matchPids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compile_matchPids

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17i4: `step_nostart` =====

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem step_nostart (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false)
    (hq1 : k + 1 < input.haystack.size → dfa.quitset.contains input.haystack[k + 1]! = false) :
    (anch = false → (j.isMatch = true ∨ mat.isSome = true) → ¬ dfa.UStart (dfa.getCachedState c j)) ∧
      (anch = false → (j.isMatch = true ∨ mat.isSome = true) →
        dfa.nfa.prefixState ∉ (dfa.getCachedState c j).decode.ids) := by
  obtain ⟨th, rs, hrep⟩ := step_rep dfa input anch c sid j k mat hN hv hno hanch hk hinv hnext hq hq1
  have hjmT : j.isMatch = (dfa.getCachedState c j).isMatch := Bool.eq_iff_iff.mpr hnext.1.2.2.1
  have hsome : ∀ m : Option HalfMatch, ((if j.isMatch then some (HalfMatch.new (dfa.matchPattern c j 0) k) else m).isSome =
      true) ↔ (j.isMatch = true ∨ m.isSome = true) := by
    intro m
    by_cases h : j.isMatch = true <;> simp [h]
  have hne_of : anch = false → dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := by
    intro ha heq
    have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr heq
    rw [← hanch] at this; rw [ha] at this; exact absurd this (by decide)
  have p2 : anch = false → (j.isMatch = true ∨ mat.isSome = true) →
      dfa.nfa.prefixState ∉ (dfa.getCachedState c j).decode.ids := by
    intro ha hm hmem
    have h1 := hrep.noprefix (hne_of ha) ((hsome mat).mpr hm)
    exact h1 ((recomp_blocks dfa.nfa _ _ hN.hwf hN.hsz hrep.ok).2.2.1 _ hmem)
  refine ⟨fun ha hm hU => ?_, p2⟩
  have hnm := ustart_nomatch dfa.nfa _ hN.hwf hN.hsz hU
  by_cases hmj : j.isMatch = true
  · rw [hjmT] at hmj; rw [hnm] at hmj; exact absurd hmj (by decide)
  · have hmat : mat.isSome = true := hm.resolve_left hmj
    exact p2 ha hm (ustart_prefix dfa.nfa _ hN.hwf hN.hsz hN.hpre (hne_of ha) hU)

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_nostart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_nostart

end Leangrep.RegexAutomata.Hybrid

-- ===== P20.17j: `scanFwd_spec` (session 420) =====
-- `step_nostart_nq`: `step_nostart` without `hq1` (PROGRESS.md session 420, Finding): `FwdInv.nostart` and `noprefix` have no
-- quit-byte premise, and `Rep` at `k + 1` is false at a quit byte under a Unicode word look, but `next_prefix` needs `Rep` at `k` only.

namespace Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem next_noprefix (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat)
    (sparses : SparseSets) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hkind : kind = .leftmostFirst) (hv : input.ValidH)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[])
    (hrep : Rep nfa input anch k S mat th rs) :
    nfa.startAnchored ≠ nfa.startUnanchored →
      (matAfter (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState k mat).isSome = true →
      nfa.prefixState ∉ recomp nfa (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState
        (unitAt input.haystack (k + 1)) := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hu : unitAt input.haystack k = .u8 input.haystack[k]! := unitAt_eq _ _ hksz
  refine next_head nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new
    (fun r => nfa.startAnchored ≠ nfa.startUnanchored → (matAfter r.1.toState k mat).isSome = true →
      nfa.prefixState ∉ recomp nfa r.1.toState (unitAt input.haystack (k + 1)))
    hwf hsz hrep.ok hs1 hs2 hstack ?_
  intro s1 s2 stk h1 h2 h2e hstk hmem
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hu, hb]
  obtain ⟨S', hS'⟩ : ∃ S', S' = tailState nfa kind b s1 s2 stk := ⟨_, rfl⟩
  have e : (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk).1.toState = S' := hS'.symm
  rw [e]
  exact (next_prefix nfa kind input anch k S mat th rs b s1 s2 stk S' hS' hwf hsz hpre hsum hkind hrev hv hanch hk hb
    h1 h2 h2e hstk hmem hrep).2.2

/-- info: 'Leangrep.RegexAutomata.Util.Determinize.next_noprefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_noprefix

end Leangrep.RegexAutomata.Util.Determinize

namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkipsH)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)
open Leangrep.RegexAutomata.Util (SparseSet SparseSets)

theorem step_nostart_nq (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) :
    (anch = false → (j.isMatch = true ∨ mat.isSome = true) → ¬ dfa.UStart (dfa.getCachedState c j)) ∧
      (anch = false → (j.isMatch = true ∨ mat.isSome = true) →
        dfa.nfa.prefixState ∉ (dfa.getCachedState c j).decode.ids) := by
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨hjok, -, hjn⟩ := hnext
  obtain ⟨hjq, hju, b', hcl, hqb', hT⟩ := hjn hq
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hS := hrep.ok
  generalize hSg : dfa.getCachedState c sid = S at hrep hT hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  have hnp := next_noprefix dfa.nfa dfa.config.getMatchKind input anch k S mat th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hN.hkind hv hanch hk hnew hnew rfl hrep
  rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz] at hnp
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hnp hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hTok : (dfa.getCachedState c j).Ok dfa.nfa := by
    rw [hT]; exact next_ok _ _ _ _ hN.hwf hN.hsz hS
  have hjmT : j.isMatch = (dfa.getCachedState c j).isMatch := Bool.eq_iff_iff.mpr hjok.2.2.1
  have hjm : j.isMatch = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch := by
    rw [hjmT, hT, heq.2.1]
  have hne_of : anch = false → dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := by
    intro ha heq'
    have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr heq'
    rw [← hanch] at this; rw [ha] at this; exact absurd this (by decide)
  have p2 : anch = false → (j.isMatch = true ∨ mat.isSome = true) →
      dfa.nfa.prefixState ∉ (dfa.getCachedState c j).decode.ids := by
    intro ha hm hmem
    have hsome : (matAfter (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)) k mat).isSome = true := by
      unfold matAfter
      by_cases h : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = true
      · simp [h]
      · have : j.isMatch = false := by rw [hjm]; simpa using h
        rcases hm with hm | hm
        · exact absurd hm (by simp [this])
        · simp [h, hm]
    have hid : (dfa.getCachedState c j).decode.ids = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).decode.ids := by
      rw [hT]; exact heq.1.symm
    rw [hid] at hmem
    exact hnp (hne_of ha) hsome ((recomp_blocks dfa.nfa _ _ hN.hwf hN.hsz
      (next_ok _ _ _ _ hN.hwf hN.hsz hS)).2.2.1 _ hmem)
  refine ⟨fun ha hm hU => ?_, p2⟩
  have hnm := ustart_nomatch dfa.nfa _ hN.hwf hN.hsz hU
  by_cases hmj : j.isMatch = true
  · rw [hjmT] at hmj; rw [hnm] at hmj; exact absurd hmj (by decide)
  · exact p2 ha hm (ustart_prefix dfa.nfa _ hN.hwf hN.hsz hN.hpre (hne_of ha) hU)

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_nostart_nq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_nostart_nq

theorem LazyStateID.untagged_flags (s : LazyStateID) (h : s.isTagged = false) :
    s.val.toNat < 2^27 ∧ s.isUnknown = false ∧ s.isDead = false ∧ s.isQuit = false ∧ s.isStart = false ∧
      s.isMatch = false ∧ s.asUsizeUntagged = s.val.toNat ∧ s.asUsizeUnchecked = s.val.toNat := by
  have hlt : s.val.toNat < 2^27 := by
    unfold LazyStateID.isTagged LazyStateID.asUsizeUnchecked LazyStateID.MAX LazyStateID.MASK_MATCH LazyStateID.MAX_BIT at h
    have : ¬ (s.val.toNat > (1 <<< (31 - 4)) - 1) := by simpa using h
    have e : (1 <<< (31 - 4) : Nat) = 2^27 := rfl
    rw [e] at this; omega
  have hb : ∀ i, 27 ≤ i → s.val.toNat.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [LazyStateID.isUnknown_eq]; exact hb 31 (by omega)
  · rw [LazyStateID.isDead_eq]; exact hb 30 (by omega)
  · rw [LazyStateID.isQuit_eq]; exact hb 29 (by omega)
  · rw [LazyStateID.isStart_eq]; exact hb 28 (by omega)
  · rw [LazyStateID.isMatch_eq]; exact hb 27 (by omega)
  · rw [LazyStateID.untagged_eq]; exact Nat.mod_eq_of_lt hlt

theorem deadId_isDead (dfa : DFA) : dfa.deadId.isDead = true := by
  unfold DFA.deadId; exact LazyStateID.isDead_toDead _

theorem scanFwd_aux (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (pos : Nat) (sid : LazyStateID)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hpos : pos ≤ input.end)
    (hinv : FwdInv dfa input anch c sid pos mat) (hu : sid.isTagged = false) :
    pos ≤ (Search.scanFwd dfa c input.haystack input.end pos sid).pos ∧
      (Search.scanFwd dfa c input.haystack input.end pos sid).pos ≤ input.end ∧
      ((Search.scanFwd dfa c input.haystack input.end pos sid).stopped = false →
        (Search.scanFwd dfa c input.haystack input.end pos sid).pos = input.end ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).next =
          (Search.scanFwd dfa c input.haystack input.end pos sid).prev ∧
        FwdInv dfa input anch c (Search.scanFwd dfa c input.haystack input.end pos sid).next input.end mat) ∧
      ((Search.scanFwd dfa c input.haystack input.end pos sid).stopped = true →
        (Search.scanFwd dfa c input.haystack input.end pos sid).pos < input.end ∧
        FwdInv dfa input anch c (Search.scanFwd dfa c input.haystack input.end pos sid).prev
          (Search.scanFwd dfa c input.haystack input.end pos sid).pos mat ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).prev.isTagged = false ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).next.isTagged = true ∧
        ((Search.scanFwd dfa c input.haystack input.end pos sid).next.isUnknown = true ∨
          NextRes dfa c (dfa.getCachedState c (Search.scanFwd dfa c input.haystack input.end pos sid).prev)
            input.haystack[(Search.scanFwd dfa c input.haystack input.end pos sid).pos]!
            (Search.scanFwd dfa c input.haystack input.end pos sid).next)) := by
  have hfl := LazyStateID.untagged_flags sid hu
  rw [Search.scanFwd]
  by_cases hp0 : ¬ pos < input.end
  · have hpe : pos = input.end := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp0)]
    refine ⟨Nat.le_refl _, hpos, fun _ => ⟨hpe, rfl, hpe ▸ hinv⟩, fun h => by simp at h⟩
  have hp : pos < input.end := by omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  have hksz : pos < input.haystack.size := Nat.lt_of_lt_of_le hp hv.end_le
  have key : dfa.nextStateUntagged c sid input.haystack[pos]! =
      c.trans[sid.asUsizeUntagged + (dfa.classes.get input.haystack[pos]!).toNat]! := by
    unfold DFA.nextStateUntagged
    rw [hfl.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2]
  rw [key]
  have hid := hinv.id
  have h3 : 3 ≤ sid.asUsizeUntagged / dfa.stride := by
    rcases hid.2 with h | h
    · exact h
    · have := deadId_isDead dfa
      rw [← h] at this; rw [hfl.2.2.1] at this; exact absurd this (by decide)
  have hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride := ⟨hid.1, h3⟩
  generalize hE : c.trans[sid.asUsizeUntagged + (dfa.classes.get input.haystack[pos]!).toNat]! = e at *
  have hres : e.isUnknown = false → NextRes dfa c (dfa.getCachedState c sid) input.haystack[pos]! e := by
    intro hk
    rw [← hE]
    exact trans_res dfa c sid input.haystack[pos]! hN.hdfa hinv.cache hsid (by rw [hE]; exact hk)
  by_cases ht : e.isTagged = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    refine ⟨Nat.le_refl _, Nat.le_of_lt hp, fun h => by simp at h, fun _ => ⟨hp, hinv, hu, ht, ?_⟩⟩
    by_cases hk : e.isUnknown = true
    · exact Or.inl hk
    · exact Or.inr (hres (by simpa using hk))
  · have ht' : e.isTagged = false := by simpa using ht
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    have hfe := LazyStateID.untagged_flags e ht'
    have hnr := hres hfe.2.1
    have hq : dfa.quitset.contains input.haystack[pos]! = false := by
      cases hc : dfa.quitset.contains input.haystack[pos]!
      · rfl
      · have := hnr.2.1 hc
        rw [hfe.2.2.2.1] at this; exact absurd this (by decide)
    have hnn := step_nostart_nq dfa input anch c sid e pos mat hN hv hno hanch hp hinv hnr hq
    have hinv' : FwdInv dfa input anch c e (pos + 1) mat :=
      { cache := hinv.cache
        tags := hinv.tags
        held := fun h => by rw [hfe.2.2.2.2.1] at h; exact absurd h (by decide)
        prog := hinv.prog
        id := ⟨hnr.1, by
          rcases Nat.lt_or_ge (e.asUsizeUntagged / dfa.stride) 3 with hlt | hge
          · rcases hnr.1.2.2.2.2.2.2 hlt with h | h | h
            · rw [hfe.2.1] at h; exact absurd h (by decide)
            · rw [hfe.2.2.1] at h; exact absurd h (by decide)
            · rw [hfe.2.2.2.1] at h; exact absurd h (by decide)
          · exact Or.inl hge⟩
        rep := fun _ hg => by
          have := step_rep dfa input anch c sid e pos mat hN hv hno hanch hp hinv hnr hq hg
          rw [show e.isMatch = false from hfe.2.2.2.2.2.1] at this
          simpa using this
        nostart := fun _ ha hm => hnn.1 ha (Or.inr hm)
        noprefix := fun _ ha hm => hnn.2 ha (Or.inr hm)
        dead := fun _ h => by
          have := deadId_isDead dfa
          rw [← h] at this; rw [hfe.2.2.1] at this; exact absurd this (by decide) }
    obtain ⟨h1, h2, h3, h4⟩ := scanFwd_aux dfa input anch c (pos + 1) e mat hN hv hno hanch (by omega) hinv' ht'
    exact ⟨by omega, h2, h3, h4⟩
termination_by input.end - pos

/-- info: 'Leangrep.RegexAutomata.Hybrid.scanFwd_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanFwd_aux

theorem scanFwd_spec (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (pos : Nat) (sid : LazyStateID)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hpos : pos < input.end)
    (hinv : FwdInv dfa input anch c sid pos mat) (hu : sid.isTagged = false) :
    pos ≤ (Search.scanFwd dfa c input.haystack input.end pos sid).pos ∧
      (Search.scanFwd dfa c input.haystack input.end pos sid).pos ≤ input.end ∧
      ((Search.scanFwd dfa c input.haystack input.end pos sid).stopped = false →
        (Search.scanFwd dfa c input.haystack input.end pos sid).pos = input.end ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).next =
          (Search.scanFwd dfa c input.haystack input.end pos sid).prev ∧
        FwdInv dfa input anch c (Search.scanFwd dfa c input.haystack input.end pos sid).next input.end mat) ∧
      ((Search.scanFwd dfa c input.haystack input.end pos sid).stopped = true →
        (Search.scanFwd dfa c input.haystack input.end pos sid).pos < input.end ∧
        FwdInv dfa input anch c (Search.scanFwd dfa c input.haystack input.end pos sid).prev
          (Search.scanFwd dfa c input.haystack input.end pos sid).pos mat ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).prev.isTagged = false ∧
        (Search.scanFwd dfa c input.haystack input.end pos sid).next.isTagged = true ∧
        ((Search.scanFwd dfa c input.haystack input.end pos sid).next.isUnknown = true ∨
          NextRes dfa c (dfa.getCachedState c (Search.scanFwd dfa c input.haystack input.end pos sid).prev)
            input.haystack[(Search.scanFwd dfa c input.haystack input.end pos sid).pos]!
            (Search.scanFwd dfa c input.haystack input.end pos sid).next)) := by
  exact scanFwd_aux dfa input anch c pos sid mat hN hv hno hanch (Nat.le_of_lt hpos) hinv hu

/-- info: 'Leangrep.RegexAutomata.Hybrid.scanFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanFwd_spec

/-! ## P20.17l: the end of the span: `final_flag` and `eoiFwd_spec` (session 421; A-53: `hpre`, `hnd`) -/

theorem find?_filter_of_imp {α : Type} (F q : α → Bool) (h : ∀ x, q x = true → F x = true) :
    ∀ l : List α, (l.filter F).find? q = l.find? q := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hF : F a = true
    · by_cases hq : q a = true
      · simp [hF, hq]
      · simp [hF, hq, ih]
    · have hq : q a = false := by
        cases hq : q a
        · rfl
        · exact absurd (h a hq) hF
      simp [hF, hq, ih]

theorem recomp_unit_eq (nfa : NFA) (input : Input) (k : Nat) (S : State) (u : Util.Alphabet.Unit)
    (hsum : nfa.LookSummary) (hS : S.Ok nfa)
    (hu : u = unitAt input.haystack k ∨
      (k < input.haystack.size ∧ ∃ b, u = .u8 b ∧ nfa.ByteEquiv b input.haystack[k]!)) :
    recomp nfa S u = recomp nfa S (unitAt input.haystack k) := by
  rcases hu with rfl | ⟨hk, b, rfl, hb⟩
  · rfl
  · rw [unitAt_eq _ _ hk]
    exact recomp_congr nfa S S _ _ hsum hS rfl rfl (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
      (Or.inr ⟨b, input.haystack[k]!, rfl, rfl, hb⟩)

theorem final_flag (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat) (u : Util.Alphabet.Unit)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hsum : nfa.LookSummary)
    (hrev : nfa.reverse = false) (hkind : kind = .leftmostFirst)
    (hu : u = unitAt input.haystack k ∨
      (k < input.haystack.size ∧ ∃ b, u = .u8 b ∧ nfa.ByteEquiv b input.haystack[k]!))
    (hrep : Rep nfa input anch k S mat th rs) :
    (succState nfa kind S u).isMatch = (th.find? fun t => nfa.isMatchState t.1).isSome ∧
      ∀ t pid, th.find? (fun t => nfa.isMatchState t.1) = some t → nfa.state t.1 = .match pid →
        (succState nfa kind S u).matchPattern 0 = pid := by
  have hS := hrep.ok
  have hu' := recomp_unit_eq nfa input k S u hsum hS hu
  obtain ⟨h1, h2⟩ := succ_match nfa kind S u hwf hsz hkind hS
  rw [hu'] at h1 h2
  have hfind : (recomp nfa S (unitAt input.haystack k)).find? nfa.isMatchState =
      (th.find? fun t => nfa.isMatchState t.1).map (·.1) := by
    have e1 := find?_filter_of_imp (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) nfa.isMatchState
      (fun x hx => matchState_F nfa hpre x hx) (recomp nfa S (unitAt input.haystack k))
    rw [hrep.ids, List.find?_map] at e1
    exact e1.symm
  refine ⟨?_, fun t pid ht hst => ?_⟩
  · rw [h1, hfind]; cases th.find? fun t => nfa.isMatchState t.1 <;> rfl
  · apply h2 t.1 pid _ hst
    rw [hfind, ht]; rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.final_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms final_flag

theorem getElem_eq_bang (a : ByteArray) (i : Nat) (h : i < a.size) : a[i] = a[i]! := by simp [h]

/-- The end of input `eoiFwd` reads (PLAN.md P21.20) is the haystack's size for an input with no end but it. -/
theorem eoi_noEnd (input : Input) (h : input.haystackEnd = input.haystack.size) :
    min input.haystackEnd input.haystack.size = input.haystack.size := by rw [h, Nat.min_self]

theorem eoiFwd_run_lt (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) (c : Cache)
    (h : input.end < min input.haystackEnd input.haystack.size) :
    ((Search.eoiFwd dfa input sid mat).runOn c).2 = ((dfa.nextState sid input.haystack[input.end]!).runOn c).2 ∧
    ∀ x, ((Search.eoiFwd dfa input sid mat).runOn c).1 = .ok x →
      ∃ j, ((dfa.nextState sid input.haystack[input.end]!).runOn c).1 = .ok j ∧ x.1 = j ∧
        (j.isMatch = true ∨ j.isQuit = false) ∧
        x.2 = (if j.isMatch then some (HalfMatch.new (dfa.matchPattern ((dfa.nextState sid input.haystack[input.end]!).runOn c).2 j 0) input.end) else mat) := by
  have e : input.getSpan.end = input.end := rfl
  have h' : input.getSpan.end < min input.haystackEnd input.haystack.size := by rw [e]; exact h
  unfold Search.eoiFwd Search.step
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h')]
  have hb : input.haystack[input.getSpan.end] = input.haystack[input.end]! :=
    getElem_eq_bang _ _ (Nat.lt_of_lt_of_le h' (Nat.min_le_right _ _))
  rw [hb]
  simp only [runOn_bind, runOn_adapt, e]
  generalize hr : (dfa.nextState sid input.haystack[input.end]!).runOn c = r
  obtain ⟨r1, c1⟩ := r
  cases r1 with
  | error e1 =>
    simp only [hr]
    refine ⟨trivial, fun x hx => ?_⟩
    simp at hx
  | ok j =>
    simp only [hr]
    by_cases hm : j.isMatch = true
    · simp only [hm, ↓reduceIte, runOn_bind, runOn_get, runOn_pure]
      refine ⟨trivial, fun x hx => ?_⟩
      cases hx
      exact ⟨j, rfl, rfl, Or.inl hm, by simp [hm]⟩
    · by_cases hq : j.isQuit = true
      · simp only [hm, hq, Bool.false_eq_true, ↓reduceIte, runOn_bind, runOn_throw]
        refine ⟨trivial, fun x hx => ?_⟩
        simp at hx
      · simp only [hm, hq, Bool.false_eq_true, ↓reduceIte, runOn_pure, runOn_bind]
        refine ⟨trivial, fun x hx => ?_⟩
        cases hx
        exact ⟨j, rfl, rfl, Or.inr (by simpa using hq), by simp [hm]⟩

theorem eoiFwd_run_ge (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) (c : Cache)
    (h : ¬ input.end < min input.haystackEnd input.haystack.size) :
    ((Search.eoiFwd dfa input sid mat).runOn c).2 = ((dfa.nextEoiState sid).runOn c).2 ∧
    ∀ x, ((Search.eoiFwd dfa input sid mat).runOn c).1 = .ok x →
      ∃ j, ((dfa.nextEoiState sid).runOn c).1 = .ok j ∧ x.1 = j ∧
        x.2 = (if j.isMatch then some (HalfMatch.new (dfa.matchPattern ((dfa.nextEoiState sid).runOn c).2 j 0)
          (min input.haystackEnd input.haystack.size)) else mat) := by
  have e : input.getSpan.end = input.end := rfl
  have h' : ¬ input.getSpan.end < min input.haystackEnd input.haystack.size := by rw [e]; exact h
  unfold Search.eoiFwd Search.step
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h')]
  simp only [runOn_bind, runOn_adapt]
  generalize hr : (dfa.nextEoiState sid).runOn c = r
  obtain ⟨r1, c1⟩ := r
  cases r1 with
  | error e1 =>
    simp only [hr]
    refine ⟨trivial, fun x hx => ?_⟩
    simp at hx
  | ok j =>
    simp only [hr]
    by_cases hm : j.isMatch = true
    · simp only [hm, ↓reduceIte, runOn_bind, runOn_get, runOn_pure]
      refine ⟨trivial, fun x hx => ?_⟩
      cases hx
      exact ⟨j, rfl, rfl, by simp [hm]⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, runOn_pure]
      refine ⟨trivial, fun x hx => ?_⟩
      cases hx
      exact ⟨j, rfl, rfl, by simp [hm]⟩

theorem find_first_le (nfa : NFA) (th : List (StateID × Nat)) (t : StateID × Nat)
    (hs : th.Pairwise (fun a b => a.2 ≤ b.2)) (ht : th.find? (fun t => nfa.isMatchState t.1) = some t) :
    ∀ x ∈ th, nfa.isMatchState x.1 = true → t.2 ≤ x.2 := by
  induction th with
  | nil => simp at ht
  | cons a rest ih =>
    intro x hx hxm
    rw [List.pairwise_cons] at hs
    by_cases ha : nfa.isMatchState a.1 = true
    · have e1 : (a :: rest).find? (fun t => nfa.isMatchState t.1) = some a := by simp [ha]
      rw [e1] at ht
      cases ht
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact hs.1 x hx
    · have ha' : nfa.isMatchState a.1 = false := by simpa using ha
      have e1 : (a :: rest).find? (fun t => nfa.isMatchState t.1) = rest.find? (fun t => nfa.isMatchState t.1) := by
        simp [ha']
      rw [e1] at ht
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxm ha
      · exact ih hs.2 ht x hx hxm

theorem post_of_acc (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (mat : Option HalfMatch) (S : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (hrep : Rep nfa input anch k S mat th rs)
    (hacc : ∀ pid s e, nfa.InputMatchH input pid s e → ∃ r, rs = some r ∧ r ≤ s) : FwdPost nfa input mat := by
  rcases hrep.record with ⟨hm0, hrs⟩ | ⟨r, p, e0, hm0, hrs, hmr, hlt, _⟩
  · subst hm0
    have hnone : ∀ pid s e, ¬ nfa.InputMatchH input pid s e := by
      intro pid s e h
      obtain ⟨r, hr, _⟩ := hacc pid s e h
      rw [hrs] at hr
      cases hr
    refine ⟨fun _ => by simpa [NFA.HalfSpecH] using hnone, ?_⟩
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

theorem eoi_cases (nfa : NFA) (input : Input) (anch : Bool) (mat : Option HalfMatch) (S : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.ValidH) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch input.end S mat th rs) :
    ∀ pid s e, nfa.InputMatchH input pid s e →
      (∃ r, rs = some r ∧ r ≤ s) ∨ ∃ q s'', (q, s'') ∈ th ∧ nfa.isMatchState q = true ∧ s'' ≤ s := by
  intro pid s e hm
  by_cases h1 : e < input.end
  · exact Or.inl (hrep.accounted pid s e hm h1)
  · have hanch' := NFA.anch_start hv hno hsa hanch hm
    have hse := hm.start_le
    obtain ⟨hs1, hend, hacc⟩ := hm
    have hee : e = input.end := by omega
    subst hee
    rw [hno] at hacc
    obtain ⟨m, hpath, hmm⟩ := hacc
    have hcap : nfa.isCaptureState m = false := by simp [NFA.isCaptureState, hmm]
    rcases hrep.covers s m hs1 (by omega) hanch' hcap hpath ⟨pid, input.end, hend, m, .refl _, hmm⟩ with
      ⟨s', hmem, hle⟩ | h
    · exact Or.inr ⟨m, s', hmem, by simp [NFA.isMatchState, hmm], hle⟩
    · exact Or.inl h

theorem eoi_post (nfa : NFA) (input : Input) (anch : Bool) (mat : Option HalfMatch) (S : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.ValidH) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch input.end S mat th rs) (m' : Option HalfMatch)
    (h1 : ∀ t pid, th.find? (fun t => nfa.isMatchState t.1) = some t → nfa.state t.1 = .match pid →
      m' = some (HalfMatch.new pid input.end))
    (h2 : th.find? (fun t => nfa.isMatchState t.1) = none → m' = mat) : FwdPost nfa input m' := by
  have hcases := eoi_cases nfa input anch mat S th rs hsa hanch hv hno hrep
  cases hf : th.find? (fun t => nfa.isMatchState t.1) with
  | none =>
    rw [h2 hf]
    refine post_of_acc nfa input anch input.end mat S th rs hrep (fun pid s e hm => ?_)
    rcases hcases pid s e hm with h | ⟨q, s'', hmem, hq, -⟩
    · exact h
    · exact absurd hf (by
        have hq' : (fun t : StateID × Nat => nfa.isMatchState t.1) (q, s'') = true := hq
        have := (List.find?_isSome (p := fun t : StateID × Nat => nfa.isMatchState t.1) (xs := th)).mpr ⟨(q, s''), hmem, hq'⟩
        intro h; rw [h] at this; simp at this)
  | some t =>
    have htm := List.find?_some hf
    have htmem := List.mem_of_find?_eq_some hf
    obtain ⟨pid, hpid⟩ : ∃ pid, nfa.state t.1 = .match pid := by
      revert htm
      simp only [NFA.isMatchState]
      cases nfa.state t.1 <;> simp
    rw [h1 t pid hf hpid]
    have hth := hrep.threads
    obtain ⟨hs1, hs2, hpath⟩ := hth.2 t htmem
    have him : nfa.InputMatchH input pid t.2 input.end :=
      ⟨hs1, Nat.le_refl _, by rw [hno]; exact ⟨t.1, hpath, hpid⟩⟩
    refine ⟨fun _ => ⟨t.2, him, fun pid' s' e' hm => ?_⟩, ?_⟩
    · rcases hcases pid' s' e' hm with ⟨r, hr, hrs⟩ | ⟨q, s'', hmem, hq, hle⟩
      · rcases hrep.record with ⟨-, hrs0⟩ | ⟨r0, p, e0, -, hrs0, -, -, hall⟩
        · rw [hrs0] at hr; cases hr
        · rw [hrs0] at hr; cases hr
          exact Nat.le_trans (hall t htmem) hrs
      · exact Nat.le_trans (find_first_le nfa th t hth.1 hf (q, s'') hmem hq) hle
    · simp only [Option.isSome_some, true_iff]
      exact ⟨pid, t.2, input.end, him⟩

theorem eoi_answer (dfa : DFA) (input : Input) (anch : Bool) (c c' : Cache) (sid j : LazyStateID)
    (u : Util.Alphabet.Unit) (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat)
    (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hrep : Rep dfa.nfa input anch input.end (dfa.getCachedState c sid) mat th rs)
    (hu : u = unitAt input.haystack input.end ∨
      (input.end < input.haystack.size ∧ ∃ b, u = .u8 b ∧ dfa.nfa.ByteEquiv b input.haystack[input.end]!))
    (hmj : j.isMatch = true ↔ (dfa.getCachedState c' j).isMatch = true)
    (hT : dfa.getCachedState c' j = succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) u)
    (m' : Option HalfMatch)
    (hm' : m' = if j.isMatch then some (HalfMatch.new (dfa.matchPattern c' j 0) input.end) else mat) :
    FwdPost dfa.nfa input m' := by
  obtain ⟨hF1, hF2⟩ := final_flag dfa.nfa dfa.config.getMatchKind input anch input.end (dfa.getCachedState c sid)
    mat th rs u hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hN.hkind hu hrep
  have hjm : j.isMatch = (th.find? fun t => dfa.nfa.isMatchState t.1).isSome := by
    have h := Bool.eq_iff_iff.mpr hmj
    rw [h, hT, hF1]
  refine eoi_post dfa.nfa input anch mat _ th rs hN.hsa hanch hv hno hrep m' (fun t pid hf hst => ?_) (fun hf => ?_)
  · have hj : j.isMatch = true := by rw [hjm, hf]; rfl
    rw [hm']
    simp only [hj, ↓reduceIte]
    congr 2
    unfold DFA.matchPattern
    by_cases h1 : (dfa.patternLen == 1) = true
    · simp only [h1, ↓reduceIte]
      obtain ⟨-, -, hpath⟩ := hrep.threads.2 t (List.mem_of_find?_eq_some hf)
      have := hN.hpid _ _ _ _ _ (⟨t.1, hpath, hst⟩ : NFA.AcceptsFrom dfa.nfa input.haystack input.haystackStart
        dfa.nfa.startAnchored pid t.2 input.end)
      exact (pid_zero pid (by have := beq_iff_eq.mp h1; omega)).symm
    · have h1' : (dfa.patternLen == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      rw [hT]
      exact hF2 t pid hf hst
  · have hj : j.isMatch = false := by rw [hjm, hf]; rfl
    rw [hm']
    simp [hj]

theorem eoiFwd_spec (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hinv : FwdInv dfa input anch c sid input.end mat) (hnd : sid.isTagged = false) :
    Cache.Pres dfa c ((Search.eoiFwd dfa input sid mat).runOn c).2 ∧
      Cache.Keeps dfa c ((Search.eoiFwd dfa input sid mat).runOn c).2 ∧
      (input.ValidH → input.anchored = .no →
        ∀ x, ((Search.eoiFwd dfa input sid mat).runOn c).1 = .ok x → FwdPost dfa.nfa input x.2) := by
  have hfl := LazyStateID.untagged_flags sid hnd
  have h3 : 3 ≤ sid.asUsizeUntagged / dfa.stride := by
    rcases hinv.id.2 with h | h
    · exact h
    · have := deadId_isDead dfa
      rw [← h, hfl.2.2.1] at this
      exact absurd this (by decide)
  have hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride := ⟨hinv.id.1, h3⟩
  have hheld : sid.isStart = true → Cache.Held dfa c sid := fun h => by
    rw [hfl.2.2.2.2.1] at h; exact absurd h (by decide)
  by_cases hlt : input.end < min input.haystackEnd input.haystack.size
  · obtain ⟨hcache, hrun⟩ := eoiFwd_run_lt dfa input sid mat c hlt
    replace hlt : input.end < input.haystack.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    obtain ⟨hP, hK, hR⟩ := DFA.nextState_spec dfa sid input.haystack[input.end]! c hN.hdfa hN.hwf hN.hsz hinv.cache
      hsid hheld
    refine ⟨hcache ▸ hP, hcache ▸ hK, fun hv hno x hx => ?_⟩
    obtain ⟨j, hj, hx1, hjq, hx2⟩ := hrun x hx
    obtain ⟨hI, -, hq1, hq2⟩ := hR j hj
    by_cases hqb : dfa.quitset.contains input.haystack[input.end]! = true
    · exfalso
      have hjQ := hq1 hqb
      have hjeq := hI.2.2.2.2.2.1 hjQ
      have hqs := (sentinel_tags dfa hN.hdfa).2.2.2.2.2.2.2.2
      rcases hjq with hm | hq
      · rw [hjeq, hqs.1] at hm; exact absurd hm (by decide)
      · rw [hjQ] at hq; exact absurd hq (by decide)
    · have hqb' : dfa.quitset.contains input.haystack[input.end]! = false := by simpa using hqb
      obtain ⟨-, -, b', hcl, -, hT⟩ := hq2 hqb'
      obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hqb')
      have hab : dfa.nfa.ByteEquiv b' input.haystack[input.end]! :=
        hN.hbyte _ _ (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b' _
          (by rw [← hN.hdfa.2.2.2.1]; exact hcl))
      exact eoi_answer dfa input anch c _ sid j (.u8 b') mat th rs hN hv hno hanch hrep
        (Or.inr ⟨hlt, b', rfl, hab⟩) hI.2.2.1 hT x.2 hx2
  · obtain ⟨hcache, hrun⟩ := eoiFwd_run_ge dfa input sid mat c hlt
    obtain ⟨hP, hK, hR⟩ := DFA.nextEoiState_spec dfa sid c hN.hdfa hN.hwf hN.hsz hinv.cache hsid hheld
    refine ⟨hcache ▸ hP, hcache ▸ hK, fun hv hno x hx => ?_⟩
    obtain ⟨j, hj, hx1, hx2⟩ := hrun x hx
    obtain ⟨hI, -, hT⟩ := hR j hj
    rw [eoi_noEnd input hv.noEnd] at hlt hx2
    have hend : input.haystack.size = input.end := by have := hv.end_le; omega
    obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun h => absurd h hlt)
    rw [hend] at hx2
    exact eoi_answer dfa input anch c _ sid j (.eoi 0) mat th rs hN hv hno hanch hrep
      (Or.inl (by unfold unitAt; rw [dif_neg hlt])) hI.2.2.1 hT x.2 (by rw [hx2])

/-- info: 'Leangrep.RegexAutomata.Hybrid.eoiFwd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eoiFwd_spec

/-- `jump_rep` with `hq`'s second conjunct asked only when the start state depends on the look-behind (`lookSetPrefixAny` not empty,
so the loop restarts, and `startState` has refused a quit byte before the new start). With `lookSetPrefixAny` empty the start state
has no `lookNeed` and `Rep` does not read the byte before `span.start`: `Contract.out` `jump-univ` (`zz\b`, a non-ASCII byte before
the candidate, `jump_rep`'s `hq` false, `repB` true, answer `some 5`). -/
theorem jump_rep_univ (nfa : NFA) (input : Input) (anch : Bool) (pre : Util.Prefilter) (p0 k : Nat) (S S2 : State)
    (th : List (StateID × Nat)) (rs : Option Nat) (span : Span) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
    (hpl : nfa.PrefixLooks) (hrev : nfa.reverse = false) (hv : input.ValidH) (hno : input.anchored = .no)
    (hsa : nfa.StartsAnchored) (hanch : anch = nfa.isAlwaysStartAnchored)
    (hskip : PrefilterSkipsH pre input (nfa.StartsH input)) (hp0 : input.start ≤ p0) (hpe : p0 ≤ input.end)
    (hk : p0 ≤ k ∧ k ≤ p0 + 1) (hrep : Rep nfa input anch k S none th rs)
    (hS : ∃ st, S = startState0 nfa nfa.startUnanchored st)
    (hf : pre.find input.haystack ⟨p0, input.end⟩ = some span) (hjump : k ≤ span.start)
    (hle : span.start ≤ input.end)
    (hS2 : (nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = S) ∨
      S2 = startState0 nfa nfa.startUnanchored
        (startOfLB nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind))
    (hq : nfa.lookSetAny.containsWordUnicode = true →
      (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
      (nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < span.start →
        input.haystack[span.start - 1]! < 0x80)) :
    ∃ th2 rs2, Rep nfa input anch span.start S2 none th2 rs2 := by
  have hsl : nfa.startUnanchored.asUsize < nfa.states.size := hwf.unanchored_lt
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  have hrs : rs = none := by
    rcases hrep.record with ⟨-, h⟩ | ⟨r, p, e, h, -⟩
    · exact h
    · cases h
  have hskip0 : ∀ p, p0 ≤ p → p < span.start → ¬ nfa.StartsH input p := by
    have h := hskip p0 hp0 hpe
    rw [hf] at h
    exact h.2
  have hpos := hrep.pos_range
  have hfresh := ustart_fresh nfa input anch k S none th rs hwf hsz hpre hsum hrev hv hno hsa hanch hrep hS
  -- `S2` is a start state, `LookOk` at `span.start`
  obtain ⟨st', hS2'⟩ : ∃ st', S2 = startState0 nfa nfa.startUnanchored st' := by
    rcases hS2 with ⟨-, rfl⟩ | h
    · exact hS
    · exact ⟨_, h⟩
  have hlook2 : LookOk nfa input span.start S2 := by
    by_cases huni : nfa.lookSetPrefixAny.isEmpty = true
    · have := (startBuilder_universal nfa st' st' hwf hsz hpl huni).1
      intro hne
      rw [hS2', this] at hne
      cases hne
    · rcases hS2 with ⟨h, -⟩ | h
      · exact absurd h huni
      · have hset : input.setStart span.start = { input with span := { input.span with start := span.start } } := by
          have hc : (input.span.end ≤ input.haystack.size && span.start ≤ input.span.end + 1) = true := by
            have := hv.end_le
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨this, by have h2 : input.end = input.span.end := rfl; omega⟩
          simp only [Input.setStart, Input.setSpan, hc, ↓reduceIte]
        rw [hset] at h
        have hv' : ({ input with span := { input.span with start := span.start } } : Input).ValidH :=
          ⟨hv.end_le, by have := hv.hs_le; show input.haystackStart ≤ span.start; omega, hv.size_lt, hv.noEnd⟩
        rw [h]
        exact start_look nfa { input with span := { input.span with start := span.start } } nfa.startUnanchored {}
          (SparseSet.new nfa.states.size) hwf hsz hsum hrev hv' (by show span.start ≤ input.end; exact hle) hsl hnw rfl
          (fun hw => ⟨(hq hw).1, (hq hw).2 (by simpa using huni)⟩)
  have hOk2 : S2.Ok nfa := by
    rw [hS2']
    exact (startBuilder_spec nfa nfa.startUnanchored st' {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hsl).2.2.1
  have hk2 : input.start ≤ span.start ∧ span.start ≤ input.end := ⟨by omega, hle⟩
  rcases Nat.eq_or_lt_of_le hjump with hkk | hkk
  · -- `k = span.start`: the same threads and record
    rcases hS2 with ⟨-, rfl⟩ | -
    · exact ⟨th, rs, by rw [← hkk]; exact hrep⟩
    · refine ⟨th, rs, ?_⟩
      rw [← hkk]
      obtain ⟨st, hSst⟩ := hS
      have hlookS : LookOk nfa input k S := hrep.look
      have heq := recomp_start_eq nfa input k st st' hwf hsz hpre hsum hrev hv
        (by have := hv.end_le; omega) (by rw [← hSst]; exact hlookS) (by rw [← hS2', hkk]; exact hlook2)
      refine
        { pos_range := hpos
          ok := hOk2
          ids := ?_
          alive := ?_
          threads := hrep.threads
          closed := hrep.closed
          record := hrep.record
          covers := hrep.covers
          look := by rw [hkk]; exact hlook2
          accounted := hrep.accounted
          prefix_last := ?_
          noprefix := fun _ h => by simp at h }
      · rw [hS2', ← heq, ← hSst]; exact hrep.ids
      · intro hanchF _
        have hne : nfa.startAnchored ≠ nfa.startUnanchored := by
          intro h
          have : nfa.isAlwaysStartAnchored = true := by
            unfold NFA.isAlwaysStartAnchored; exact (stateID_beq_iff _ _).mpr h
          rw [hanch, this] at hanchF; exact absurd hanchF (by simp)
        exact ustart_prefix nfa S2 hwf hsz hpre hne ⟨st', hS2'⟩
      · intro hne _
        rw [hS2']
        exact start_prefix_last nfa st' _ hwf hsz hpre hne
  · -- `k < span.start`
    have hkey : ∀ pid s e, nfa.InputMatchH input pid s e → s ≤ k → k ≤ e → False := by
      intro pid s e hm hsk hke
      have hanch' := NFA.anch_start hv hno hsa hanch hm
      obtain ⟨hs1, hend, hacc⟩ := hm
      rw [hno] at hacc
      obtain ⟨q, hq', p1, hu⟩ := match_cut nfa input pid s e k hsk hke hend hacc
      rcases hrep.covers s q hs1 (by omega) hanch' hq' p1 hu with ⟨s', hmem, -⟩ | ⟨r, hr, -⟩
      · obtain ⟨pid', e', he', m, hp, hm'⟩ := hu
        have hacc' : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid' k e' :=
          ⟨m, (hfresh (q, s') hmem).trans hp, hm'⟩
        exact hskip0 k hk.1 hkk ⟨pid', e', hpos.1, he', by rw [hno]; exact hacc'⟩
      · rw [hrs] at hr; cases hr
    have hold : ∀ s q, input.start ≤ s → s < span.start → nfa.isCaptureState q = false →
        NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, span.start) →
        nfa.Useful input q span.start → False := by
      intro s q hs1 hs2 _ hp hu
      obtain ⟨pid, e, he, m, hp2, hm⟩ := hu
      have hm' : nfa.InputMatchH input pid s e := ⟨hs1, he, by rw [hno]; exact ⟨m, hp.trans hp2, hm⟩⟩
      have hle2 := NFA.Path.pos_le hp2
      by_cases hsk : s ≤ k
      · exact hkey pid s e hm' hsk (by omega)
      · exact hskip0 s (by omega) hs2 ⟨pid, e, hm'⟩
    have hacc : ∀ pid s e, nfa.InputMatchH input pid s e → span.start ≤ e := by
      intro pid s e hm
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have hse := hm.start_le
      by_cases hsk : s ≤ k
      · by_cases hek : e < k
        · obtain ⟨r, hr, -⟩ := hrep.accounted pid s e hm hek
          rw [hrs] at hr; cases hr
        · exact hkey pid s e hm hsk (by omega)
      · exact hskip0 s (by omega) (by omega) ⟨pid, e, hm⟩
    obtain ⟨th2, hth2⟩ := startRep nfa input anch span.start st' hwf hsz hpre hsum hrev hv hno hsa hanch hk2
      (by rw [← hS2']; exact hlook2) hold hacc
    exact ⟨th2, none, by rw [hS2']; exact hth2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.jump_rep_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jump_rep_univ


/-- The match state a transition gives names a match: the thread list at `k` holds a match thread (`final_flag`, `Rep` at `k`
only). -/
theorem step_match_some (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) (hj : j.isMatch = true) :
    ∃ pid s e, dfa.nfa.InputMatchH input pid s e := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨hjok, -, hjn⟩ := hnext
  obtain ⟨-, -, b', hcl, -, hT⟩ := hjn hq
  have hab : dfa.nfa.ByteEquiv b' input.haystack[k]! :=
    hN.hbyte _ _ (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b' _
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl))
  obtain ⟨hF1, -⟩ := final_flag dfa.nfa dfa.config.getMatchKind input anch k (dfa.getCachedState c sid)
    mat th rs (.u8 b') hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hN.hkind (Or.inr ⟨hksz, b', rfl, hab⟩) hrep
  have hjm : (succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) (.u8 b')).isMatch = true := by
    rw [← hT]; exact hjok.2.2.1.mp hj
  rw [hF1] at hjm
  obtain ⟨t, hf⟩ := Option.isSome_iff_exists.mp hjm
  have htm := List.find?_some hf
  have htmem := List.mem_of_find?_eq_some hf
  obtain ⟨pid, hpid⟩ : ∃ pid, dfa.nfa.state t.1 = .match pid := by
    revert htm
    simp only [NFA.isMatchState]
    cases dfa.nfa.state t.1 <;> simp
  obtain ⟨hs1, hs2, hpath⟩ := hrep.threads.2 t htmem
  exact ⟨pid, t.2, k, hs1, by omega, by rw [hno]; exact ⟨t.1, hpath, hpid⟩⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_match_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_match_some


/-- `DFA.nextEoiState` of the dead ID is the dead ID and leaves the cache as it is (the dead row's last cell: `Cache.Ok.sentinels`;
the same as the first half of session 428's `nextEoiState_sentinel`, which lives in the module that imports this one). -/
theorem nextEoiState_deadId (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    (dfa.nextEoiState dfa.deadId).runOn c = (.ok dfa.deadId, c) := by
  obtain ⟨-, hbd, -, h2, h257, -⟩ := hdfa.facts
  have hasz : dfa.classes.eoi.asUsize = dfa.classes.alphabetLen - 1 := eoi_get _ h257
  have hcls : dfa.classes.alphabetLen - 1 < dfa.classes.alphabetLen := by omega
  have hs := hc.sentinels.2.2.2 (dfa.classes.alphabetLen - 1) hcls
  rw [nextEoiState_run, hasz, deadId_untagged dfa hdfa, hs.2.1, deadId_unknown dfa hdfa]
  rfl

/-- `eoiFwd` from the dead ID leaves the cache as it is and the record as it is: the dead row loops on every byte, and
`nextEoiState` of the dead ID is the dead ID (`Contract2.out`). -/
theorem eoiFwd_dead (dfa : DFA) (input : Input) (c : Cache) (mat : Option HalfMatch) (hdfa : dfa.Wf)
    (hc : Cache.Ok dfa c) :
    (Search.eoiFwd dfa input dfa.deadId mat).runOn c = (.ok (dfa.deadId, mat), c) := by
  obtain ⟨-, -, -, -, -, hdm, hdq, -⟩ := sentinel_tags dfa hdfa
  have e : input.getSpan.end = input.end := rfl
  by_cases hlt : input.end < min input.haystackEnd input.haystack.size
  · have h' : input.getSpan.end < min input.haystackEnd input.haystack.size := by rw [e]; exact hlt
    unfold Search.eoiFwd Search.step
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h')]
    simp only [runOn_bind, runOn_adapt, nextState_dead dfa c _ hdfa hc, hdm, hdq]
    rfl
  · have h' : ¬ input.getSpan.end < min input.haystackEnd input.haystack.size := by rw [e]; exact hlt
    unfold Search.eoiFwd Search.step
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false h')]
    simp only [runOn_bind, runOn_adapt, nextEoiState_deadId dfa c hdfa hc, hdm]
    rfl

/-- info: 'Leangrep.RegexAutomata.Hybrid.eoiFwd_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eoiFwd_dead


/-- P20.17n's argument for a start-tagged `sid` at `input.end` (A-53, the review): `eoiFwd_spec` with `hnd` replaced by
`sid ≠ dfa.deadId`; its proof is `eoiFwd_spec`'s with `h3` from `hinv.id.2` (the dead disjunct excluded) and `hheld` from
`hinv.held`. -/
theorem eoiFwd_spec_tagged (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hinv : FwdInv dfa input anch c sid input.end mat) (hnd : sid ≠ dfa.deadId) :
    Cache.Pres dfa c ((Search.eoiFwd dfa input sid mat).runOn c).2 ∧
      Cache.Keeps dfa c ((Search.eoiFwd dfa input sid mat).runOn c).2 ∧
      (input.ValidH → input.anchored = .no →
        ∀ x, ((Search.eoiFwd dfa input sid mat).runOn c).1 = .ok x → FwdPost dfa.nfa input x.2) := by
  have h3 : 3 ≤ sid.asUsizeUntagged / dfa.stride := by
    rcases hinv.id.2 with h | h
    · exact h
    · exact absurd h hnd
  have hsid : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride := ⟨hinv.id.1, h3⟩
  have hheld : sid.isStart = true → Cache.Held dfa c sid := hinv.held
  by_cases hlt : input.end < min input.haystackEnd input.haystack.size
  · obtain ⟨hcache, hrun⟩ := eoiFwd_run_lt dfa input sid mat c hlt
    replace hlt : input.end < input.haystack.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    obtain ⟨hP, hK, hR⟩ := DFA.nextState_spec dfa sid input.haystack[input.end]! c hN.hdfa hN.hwf hN.hsz hinv.cache
      hsid hheld
    refine ⟨hcache ▸ hP, hcache ▸ hK, fun hv hno x hx => ?_⟩
    obtain ⟨j, hj, hx1, hjq, hx2⟩ := hrun x hx
    obtain ⟨hI, -, hq1, hq2⟩ := hR j hj
    by_cases hqb : dfa.quitset.contains input.haystack[input.end]! = true
    · exfalso
      have hjQ := hq1 hqb
      have hjeq := hI.2.2.2.2.2.1 hjQ
      have hqs := (sentinel_tags dfa hN.hdfa).2.2.2.2.2.2.2.2
      rcases hjq with hm | hq
      · rw [hjeq, hqs.1] at hm; exact absurd hm (by decide)
      · rw [hjQ] at hq; exact absurd hq (by decide)
    · have hqb' : dfa.quitset.contains input.haystack[input.end]! = false := by simpa using hqb
      obtain ⟨-, -, b', hcl, -, hT⟩ := hq2 hqb'
      obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hqb')
      have hab : dfa.nfa.ByteEquiv b' input.haystack[input.end]! :=
        hN.hbyte _ _ (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b' _
          (by rw [← hN.hdfa.2.2.2.1]; exact hcl))
      exact eoi_answer dfa input anch c _ sid j (.u8 b') mat th rs hN hv hno hanch hrep
        (Or.inr ⟨hlt, b', rfl, hab⟩) hI.2.2.1 hT x.2 hx2
  · obtain ⟨hcache, hrun⟩ := eoiFwd_run_ge dfa input sid mat c hlt
    obtain ⟨hP, hK, hR⟩ := DFA.nextEoiState_spec dfa sid c hN.hdfa hN.hwf hN.hsz hinv.cache hsid hheld
    refine ⟨hcache ▸ hP, hcache ▸ hK, fun hv hno x hx => ?_⟩
    obtain ⟨j, hj, hx1, hx2⟩ := hrun x hx
    obtain ⟨hI, -, hT⟩ := hR j hj
    rw [eoi_noEnd input hv.noEnd] at hlt hx2
    have hend : input.haystack.size = input.end := by have := hv.end_le; omega
    obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun h => absurd h hlt)
    rw [hend] at hx2
    exact eoi_answer dfa input anch c _ sid j (.eoi 0) mat th rs hN hv hno hanch hrep
      (Or.inl (by unfold unitAt; rw [dif_neg hlt])) hI.2.2.1 hT x.2 (by rw [hx2])

/-- info: 'Leangrep.RegexAutomata.Hybrid.eoiFwd_spec_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eoiFwd_spec_tagged

/-! ## P20.17n2: the dead ID after a transition (session 430)

`next_dead_facts`: when the state `next` makes from `S` on the byte at `k` has no NFA state and is no match state, no thread of
`th` has a match thread before it and a byte move at `k` (its target and the first non-capture state after it would be in the
new state), and the prefix's loop state is not in `S`. It reads `Rep` at `k` only (`next_stage1`, `nextTail_state`): the byte
at `k + 1` is never read. `step_dead_post` is `rep_post_dead`'s argument at `k`. No lean-regex file is followed. -/

/-- A path from `a` that ends in a non-capture state passes a first non-capture state `x`, reached from `a` through capture states
only: an `EpsReachL` chain (for any look-around facts `L`), so the DFA's closure of `a` holds `x`. -/
theorem path_first_nc (nfa : NFA) (hay : ByteArray) (hs : Nat) (L : Leangrep.RegexSyntax.Hir.LookSet) :
    ∀ (a z : StateID × Nat), NFA.Path nfa hay hs a z → nfa.isCaptureState z.1 = false →
      ∃ x, nfa.isCaptureState x = false ∧ nfa.EpsReachL L (fun _ => False) a.1 x := by
  intro a z h
  induction h with
  | refl x => intro hz; exact ⟨x.1, hz, .refl _ id⟩
  | step x y z h1 h2 ih =>
    intro hz
    obtain ⟨xs, xi⟩ := x
    obtain ⟨ys, yi⟩ := y
    by_cases hc : nfa.isCaptureState xs = false
    · exact ⟨xs, hc, .refl _ id⟩
    · obtain ⟨x', hx', hr⟩ := ih hz
      obtain ⟨nx, pid, g, slot, hst⟩ : ∃ next pid g slot, nfa.state xs = .capture next pid g slot := by
        revert hc
        unfold NFA.isCaptureState
        cases hst : nfa.state xs <;> simp
      cases h1 with
      | capture _ next' _ _ _ _ h =>
        rw [hst] at h
        cases h
        exact ⟨x', hx', .step xs _ x' id (by simp [NFA.EpsStepL, hst]) hr⟩
      | byteRange _ t _ b h => rw [hst] at h; cases h
      | sparse _ st t _ b h => rw [hst] at h; cases h
      | look _ l n _ h => rw [hst] at h; cases h
      | union _ alts n _ h => rw [hst] at h; cases h
      | binaryUnion1 _ a b _ h => rw [hst] at h; cases h
      | binaryUnion2 _ a b _ h => rw [hst] at h; cases h

/-- `match_cut` with the shape of the state `q` at `k`: the match state itself, or the source of a byte move at `k` whose target
reaches the match. -/
theorem match_cut' (nfa : NFA) (input : Input) (pid : PatternID) (s e k : Nat) (hs : s ≤ k) (hk : k ≤ e)
    (he : e ≤ input.end)
    (hacc : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid s e) :
    ∃ q, nfa.isCaptureState q = false ∧
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, k) ∧ nfa.Useful input q k ∧
      (nfa.isMatchState q = true ∨ ∃ y m pid' e', NFA.Step nfa input.haystack input.haystackStart (q, k) (y, k + 1) ∧
        NFA.Path nfa input.haystack input.haystackStart (y, k + 1) (m, e') ∧ nfa.state m = .match pid') := by
  obtain ⟨m, hpath, hm⟩ := hacc
  by_cases hke : k = e
  · subst hke
    refine ⟨m, ?_, hpath, ⟨pid, k, he, m, .refl _, hm⟩, Or.inl ?_⟩
    · simp [NFA.isCaptureState, hm]
    · simp [NFA.isMatchState, hm]
  · obtain ⟨q1, p1, p2⟩ := NFA.Path.split_at hpath (Nat.le_succ_of_le hs) (show k + 1 ≤ e by omega)
    obtain ⟨q0, t, p3, hst, hr⟩ := NFA.Path.byte_split p1 hs
    refine ⟨q0, ?_, p3, NFA.Useful.of_step ⟨pid, e, he, m, p2, hm⟩ hst hr, Or.inr ⟨t, m, pid, e, hst, hr.toPath.trans p2, hm⟩⟩
    rcases NFA.Step.succ_cases hst with ⟨tr, b, h, _⟩ | ⟨sp, tr, b, h, _⟩ <;> simp [NFA.isCaptureState, h]

/-- The dead ID of a cache that holds its invariant holds `State.dead` (the sentinel row 1). -/
theorem getCachedState_deadId (dfa : DFA) (c : Cache) (hdfa : dfa.Wf) (hc : Cache.Ok dfa c) :
    dfa.getCachedState c dfa.deadId = State.dead := by
  have hpos : 0 < dfa.stride := by have := hdfa.facts.2.2.2.1; have := hdfa.facts.2.2.1; omega
  rw [getCachedState_eq, deadId_untagged dfa hdfa, Nat.div_self hpos]
  exact hc.sentinels.2.1

theorem next_dead_facts (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat)
    (sparses : SparseSets) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hrev : nfa.reverse = false) (hkind : kind = .leftmostFirst) (hv : input.ValidH)
    (hk : k < input.end)
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[])
    (hrep : Rep nfa input anch k S mat th rs) :
    (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.decode.ids = [] →
    (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch = false →
      (∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false) ∧
      (∀ t ∈ th, ∀ y m pid e',
        NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
        NFA.Path nfa input.haystack input.haystackStart (y, k + 1) (m, e') → nfa.state m = .match pid → False) ∧
      (nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ recomp nfa S (unitAt input.haystack k) → False) := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hu : unitAt input.haystack k = .u8 input.haystack[k]! := unitAt_eq _ _ hksz
  refine next_head nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new
    (fun r => r.1.toState.decode.ids = [] → r.1.toState.isMatch = false →
      (∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false) ∧
      (∀ t ∈ th, ∀ y m pid e',
        NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
        NFA.Path nfa input.haystack input.haystackStart (y, k + 1) (m, e') → nfa.state m = .match pid → False) ∧
      (nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ recomp nfa S (unitAt input.haystack k) → False))
    hwf hsz hrep.ok hs1 hs2 hstack ?_
  intro s1 s2 stk h1 h2 h2e hstk hmem
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  have e : nextTail nfa kind (unitAt input.haystack k) StateBuilderEmpty.new s1 s2 stk =
      nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk := by rw [hu, hb]
  rw [e]
  intro hids hM
  obtain ⟨-, -, -, -, hids', hM', -⟩ := nextTail_state nfa kind (.u8 b) s1 s2 stk hwf hsz hkind h1 h2 hstk
  obtain ⟨Wt, hW1, -, -, hW4, hW5⟩ := next_stage1 nfa kind input anch k S mat th rs b s1 s2 stk hwf hsz hpre hkind hrev
    hv hk hb h1 h2 h2e hstk hmem hrep
  rw [hM', hmem] at hM
  have hnm : ∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false := by
    intro q hq
    have := List.find?_eq_none.mp (by simpa using hM) q hq
    simpa using this
  rw [hids'] at hids
  have hnone : ∀ x, nfa.isCaptureState x = false → x ∈ SparseSet.members
      (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk).2.1.set2 → False := by
    intro x hx hxm
    have : x ∈ (SparseSet.members (nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk).2.1.set2).filter
        (fun q => nfa.isCaptureState q = false) := List.mem_filter.mpr ⟨hxm, by simpa using hx⟩
    rw [hids] at this
    simp at this
  have hthR : ∀ t ∈ th, t.1 ∈ recomp nfa S (unitAt input.haystack k) := by
    intro t ht
    have : t.1 ∈ th.map (·.1) := List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [← hrep.ids] at this
    exact (List.mem_filter.mp this).1
  have htw : th.takeWhile (fun t => !nfa.isMatchState t.1) = th := by
    apply takeWhile_of_all'
    intro t ht
    simp [hnm _ (hthR t ht)]
  refine ⟨hnm, ?_, ?_⟩
  · intro t ht y m pid e' hst hp hm
    obtain ⟨x, hxc, hreach⟩ := path_first_nc nfa input.haystack input.haystackStart (behindLook nfa b) (y, k + 1) (m, e') hp
      (by simp [NFA.isCaptureState, hm])
    obtain ⟨τ, hτ, -⟩ := hW4 t (by rw [htw]; exact ht) y hst x hreach
    have : x ∈ Wt.map (·.1) := List.mem_map.mpr ⟨_, hτ, rfl⟩
    rw [hW1] at this
    exact hnone x hxc this
  · intro hne hmemP
    have hLS : LoopStepped nfa (recomp nfa S (unitAt input.haystack k)) := by
      refine ⟨hne, ?_⟩
      rw [takeWhile_of_all' _ _ (fun q hq => by simp [hnm q hq])]
      exact hmemP
    obtain ⟨τ, hτ, -⟩ := hW5 hLS nfa.startUnanchored (.refl _ id)
    have : nfa.startUnanchored ∈ Wt.map (·.1) := List.mem_map.mpr ⟨_, hτ, rfl⟩
    rw [hW1] at this
    refine hnone _ ?_ this
    have := (hpre hne).1
    simp [NFA.isCaptureState, this]

/-- A transition on a byte that is no quit byte into the dead ID leaves `mat` the right answer, whatever the byte after it is:
`State.dead` has no NFA state, so no thread survives the byte, and `Rep.covers` at `k` (not at `k + 1`) accounts for every
match. `step_rep` needs `hq1`, which the quit byte at `k + 1` denies. After `step_nostart_nq`. -/
theorem step_dead_post (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) (hj : j = dfa.deadId) :
    FwdPost dfa.nfa input mat := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨-, -, hjn⟩ := hnext
  obtain ⟨-, -, b', hcl, -, hT⟩ := hjn hq
  have hS := hrep.ok
  have hdead := getCachedState_deadId dfa c hN.hdfa hinv.cache
  rw [← hj] at hdead
  generalize hSg : dfa.getCachedState c sid = S at hrep hT hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hsucc : succState dfa.nfa dfa.config.getMatchKind S (.u8 b') = State.dead := by rw [← hT]; exact hdead
  have hids0 : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).decode.ids = [] := by
    rw [heq.1, hsucc]; exact dead_ids
  have hM0 : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = false := by
    rw [heq.2.1, hsucc]; exact dead_isMatch
  have hids' : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.decode.ids = [] := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb]; exact hids0
  have hM' : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch = false := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb]; exact hM0
  obtain ⟨hC, hA, hB⟩ := next_dead_facts dfa.nfa dfa.config.getMatchKind input anch k S mat th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hrev hN.hkind hv hk hnew hnew rfl hrep hids' hM'
  have hne_of : anch = false → dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := by
    intro ha heq'
    have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr heq'
    rw [← hanch] at this; rw [ha] at this; exact absurd this (by decide)
  refine post_of_acc dfa.nfa input anch k mat S th rs hrep ?_
  intro pid s e hm
  have hrange := hrep.pos_range
  by_cases h1 : e < k
  · exact hrep.accounted pid s e hm h1
  · have hanch' := NFA.anch_start hv hno hN.hsa hanch hm
    by_cases h2 : k < s
    · rcases hrep.record with ⟨hm0, hrs⟩ | ⟨r, p, e0, hm0, hrs, hmr, hlt, _⟩
      · exfalso
        by_cases ha : anch = true
        · have := hanch' ha
          omega
        · have ha' : anch = false := by simpa using ha
          exact hB (hne_of ha') ((recomp_blocks dfa.nfa _ _ hN.hwf hN.hsz hS).2.2.1 _ (hrep.alive ha' hm0))
      · exact ⟨r, hrs, by have := hmr.start_le; omega⟩
    · obtain ⟨hs1, hend, hacc⟩ := hm
      rw [hno] at hacc
      obtain ⟨q, hqc, p1, hu, hcond⟩ := match_cut' dfa.nfa input pid s e k (by omega) (by omega) hend hacc
      rcases hrep.covers s q hs1 (by omega) hanch' hqc p1 hu with ⟨s', hmem, _⟩ | h
      · exfalso
        rcases hcond with hmq | ⟨y, m, pid', e', hst, hp, hm'⟩
        · have hqR : q ∈ recomp dfa.nfa S (unitAt input.haystack k) := by
            have : q ∈ th.map (·.1) := List.mem_map.mpr ⟨(q, s'), hmem, rfl⟩
            rw [← hrep.ids] at this
            exact (List.mem_filter.mp this).1
          have := hC q hqR
          rw [hmq] at this
          exact absurd this (by decide)
        · exact hA (q, s') hmem y m pid' e' hst hp hm'
      · exact h

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_dead_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_dead_post

/-! ## P20.17n3: the start exit that finds no candidate (session 431)

`step_start_none` is `jump_none`'s argument at `k` with `Rep` at `k` (`FwdInv.rep`) and the transition's facts in place of `Rep`
at `k + 1`, which reads the byte at `k + 1`. `hU` (A-57, PR-59) says the state the transition reached is an unanchored start
state: the start tag alone does not (`Cache.IdOk` does not read it). A thread of `th` that has a byte move at `k` whose target
reaches a match leads, by `next_start_facts`, to an ID of that state; `ustart_ids_fresh` makes it a fresh start at `k + 1` under
the look-behind facts (`behindLook_sound`, the byte at `k`), which `PrefilterSkipsH` and the prefilter's `none` from `k` exclude.
`next_rep` at `k + 1` is not used. No lean-regex file is followed. -/

/-- `path_first_nc` with the rest of the path: the first non-capture state `x` of a path that ends in a non-capture state is
reached from `a` through capture states only, and the path continues from `x` at the same position. -/
theorem path_first_nc' (nfa : NFA) (hay : ByteArray) (hs : Nat) (L : Leangrep.RegexSyntax.Hir.LookSet) :
    ∀ (a z : StateID × Nat), NFA.Path nfa hay hs a z → nfa.isCaptureState z.1 = false →
      ∃ x, nfa.isCaptureState x = false ∧ nfa.EpsReachL L (fun _ => False) a.1 x ∧
        NFA.Path nfa hay hs (x, a.2) z := by
  intro a z h
  induction h with
  | refl x => intro hz; exact ⟨x.1, hz, .refl _ id, .refl _⟩
  | step x y z h1 h2 ih =>
    intro hz
    obtain ⟨xs, xi⟩ := x
    obtain ⟨ys, yi⟩ := y
    by_cases hc : nfa.isCaptureState xs = false
    · exact ⟨xs, hc, .refl _ id, .step _ _ _ h1 h2⟩
    · obtain ⟨x', hx', hr, hp⟩ := ih hz
      obtain ⟨nx, pid, g, slot, hst⟩ : ∃ next pid g slot, nfa.state xs = .capture next pid g slot := by
        revert hc
        unfold NFA.isCaptureState
        cases hst : nfa.state xs <;> simp
      cases h1 with
      | capture _ next' _ _ _ _ h =>
        rw [hst] at h
        cases h
        exact ⟨x', hx', .step xs _ x' id (by simp [NFA.EpsStepL, hst]) hr, hp⟩
      | byteRange _ t _ b h => rw [hst] at h; cases h
      | sparse _ st t _ b h => rw [hst] at h; cases h
      | look _ l n _ h => rw [hst] at h; cases h
      | union _ alts n _ h => rw [hst] at h; cases h
      | binaryUnion1 _ a b _ h => rw [hst] at h; cases h
      | binaryUnion2 _ a b _ h => rw [hst] at h; cases h

/-- `match_cut'` with the end `e` itself in the path from the byte move's target (`match_cut'` leaves it as some `e'`). -/
theorem match_cut'' (nfa : NFA) (input : Input) (pid : PatternID) (s e k : Nat) (hs : s ≤ k) (hk : k ≤ e)
    (he : e ≤ input.end)
    (hacc : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid s e) :
    ∃ q, nfa.isCaptureState q = false ∧
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, k) ∧ nfa.Useful input q k ∧
      (nfa.isMatchState q = true ∨ ∃ y m pid', NFA.Step nfa input.haystack input.haystackStart (q, k) (y, k + 1) ∧
        NFA.Path nfa input.haystack input.haystackStart (y, k + 1) (m, e) ∧ nfa.state m = .match pid') := by
  obtain ⟨m, hpath, hm⟩ := hacc
  by_cases hke : k = e
  · subst hke
    refine ⟨m, ?_, hpath, ⟨pid, k, he, m, .refl _, hm⟩, Or.inl ?_⟩
    · simp [NFA.isCaptureState, hm]
    · simp [NFA.isMatchState, hm]
  · obtain ⟨q1, p1, p2⟩ := NFA.Path.split_at hpath (Nat.le_succ_of_le hs) (show k + 1 ≤ e by omega)
    obtain ⟨q0, t, p3, hst, hr⟩ := NFA.Path.byte_split p1 hs
    refine ⟨q0, ?_, p3, NFA.Useful.of_step ⟨pid, e, he, m, p2, hm⟩ hst hr, Or.inr ⟨t, m, pid, hst, hr.toPath.trans p2, hm⟩⟩
    rcases NFA.Step.succ_cases hst with ⟨tr, b, h, _⟩ | ⟨sp, tr, b, h, _⟩ <;> simp [NFA.isCaptureState, h]

/-- An `EpsReachL` chain from a state that is no prefix state ends in one, when the NFA has two start states. -/
theorem epsReachL_nonprefix (nfa : NFA) (L : Leangrep.RegexSyntax.Hir.LookSet) (hwf : nfa.WF) (hpre : nfa.PrefixShape)
    (hne : nfa.startAnchored ≠ nfa.startUnanchored) {a x : StateID} (h : nfa.EpsReachL L (fun _ => False) a x)
    (ha : a.asUsize < nfa.states.size) (hp : nfa.isPrefixState a = false) : nfa.isPrefixState x = false := by
  induction h with
  | refl a _ => exact hp
  | step a b c _ hs _ ih =>
    have hn := epsStepL_mem_succs nfa L a b hs
    exact ih (hwf.succs_lt a ha b hn) (succ_not_prefix nfa a b hpre hne ha hp hn)

/-- `next_dead_facts` for a state that is no match state, with the new state's IDs in place of the dead state's: no state of
`recomp` is a match state, and a non-capture state reached under the look facts of the byte from the target of a byte move of
a thread of `th` is an ID of the new state. It reads `Rep` at `k` only (`next_stage1`, `nextTail_state`). -/
theorem next_start_facts (nfa : NFA) (kind : MatchKind) (input : Input) (anch : Bool) (k : Nat) (S : State)
    (mat : Option HalfMatch) (th : List (StateID × Nat)) (rs : Option Nat)
    (sparses : SparseSets) (stack : Stack)
    (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hrev : nfa.reverse = false) (hkind : kind = .leftmostFirst) (hv : input.ValidH)
    (hk : k < input.end)
    (hs1 : sparses.set1.Wf nfa.states.size) (hs2 : sparses.set2.Wf nfa.states.size) (hstack : stack.items = #[])
    (hrep : Rep nfa input anch k S mat th rs) :
    (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch = false →
      (∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false) ∧
      (∀ t ∈ th, ∀ y x, NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
        nfa.EpsReachL (behindLook nfa input.haystack[k]!) (fun _ => False) y x → nfa.isCaptureState x = false →
        x ∈ (next nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.decode.ids) := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hu : unitAt input.haystack k = .u8 input.haystack[k]! := unitAt_eq _ _ hksz
  refine next_head nfa kind sparses stack S (unitAt input.haystack k) StateBuilderEmpty.new
    (fun r => r.1.toState.isMatch = false →
      (∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false) ∧
      (∀ t ∈ th, ∀ y x, NFA.Step nfa input.haystack input.haystackStart (t.1, k) (y, k + 1) →
        nfa.EpsReachL (behindLook nfa input.haystack[k]!) (fun _ => False) y x → nfa.isCaptureState x = false →
        x ∈ r.1.toState.decode.ids))
    hwf hsz hrep.ok hs1 hs2 hstack ?_
  intro s1 s2 stk h1 h2 h2e hstk hmem
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  have e : nextTail nfa kind (unitAt input.haystack k) StateBuilderEmpty.new s1 s2 stk =
      nextTail nfa kind (.u8 b) StateBuilderEmpty.new s1 s2 stk := by rw [hu, hb]
  rw [e, hb]
  intro hM
  obtain ⟨-, -, -, -, hids', hM', -⟩ := nextTail_state nfa kind (.u8 b) s1 s2 stk hwf hsz hkind h1 h2 hstk
  obtain ⟨Wt, hW1, -, -, hW4, -⟩ := next_stage1 nfa kind input anch k S mat th rs b s1 s2 stk hwf hsz hpre hkind hrev
    hv hk hb h1 h2 h2e hstk hmem hrep
  rw [hM', hmem] at hM
  have hnm : ∀ q ∈ recomp nfa S (unitAt input.haystack k), nfa.isMatchState q = false := by
    intro q hq
    have := List.find?_eq_none.mp (by simpa using hM) q hq
    simpa using this
  have hthR : ∀ t ∈ th, t.1 ∈ recomp nfa S (unitAt input.haystack k) := by
    intro t ht
    have : t.1 ∈ th.map (·.1) := List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [← hrep.ids] at this
    exact (List.mem_filter.mp this).1
  have htw : th.takeWhile (fun t => !nfa.isMatchState t.1) = th := by
    apply takeWhile_of_all'
    intro t ht
    simp [hnm _ (hthR t ht)]
  refine ⟨hnm, ?_⟩
  intro t ht y x hst hreach hxc
  obtain ⟨τ, hτ, -⟩ := hW4 t (by rw [htw]; exact ht) y hst x hreach
  have hxm : x ∈ Wt.map (·.1) := List.mem_map.mpr ⟨_, hτ, rfl⟩
  rw [hW1] at hxm
  rw [hids']
  exact List.mem_filter.mpr ⟨hxm, by simpa using hxc⟩

/-- The IDs of an unanchored start state (that are no prefix state) are fresh starts at `pos`, given that the state's look-behind
facts hold at `pos` (the look-ahead facts are never read: `ustart_fresh` with `LookOk` replaced by the behind half). -/
theorem ustart_ids_fresh (nfa : NFA) (input : Input) (pos : Nat) (st : Start) (hwf : nfa.WF)
    (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape)
    (hlh : (startState0 nfa nfa.startUnanchored st).lookNeed.isEmpty = false → ∀ q l n, nfa.state q = .look l n →
      (startState0 nfa nfa.startUnanchored st).lookHave.contains l = true →
        nfa.lookMatcher.matches l input.haystack pos input.haystackStart = true) :
    ∀ x ∈ (startState0 nfa nfa.startUnanchored st).decode.ids,
      (nfa.startAnchored ≠ nfa.startUnanchored → nfa.isPrefixState x = false) →
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, pos) (x, pos) := by
  have hnw := (sparseSet_new_wf nfa.states.size hsz).1
  obtain ⟨new, hnew, hcl, hids, hLH, hpfx⟩ := startNew nfa st {} (SparseSet.new nfa.states.size)
    (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches) (startState0 nfa nfa.startUnanchored st) hwf hsz hpre
    hnw rfl rfl rfl
  have hOk : (startState0 nfa nfa.startUnanchored st).Ok nfa :=
    (startBuilder_spec nfa nfa.startUnanchored st {} (SparseSet.new nfa.states.size) hwf hsz hnw rfl hwf.unanchored_lt).2.2.1
  obtain ⟨-, hneed⟩ := Ok_facts nfa _ hOk hsz
  intro x hx hnp
  have hx' := hx
  rw [hids] at hx'
  obtain ⟨hxn, -⟩ := List.mem_filter.mp hx'
  have hag : ∀ y ∈ new, ∀ z, nfa.EpsStepL (setLookbehindFromStart nfa st StateBuilderEmpty.new.intoMatches).lookHave y z →
      nfa.EpsStep input.haystack input.haystackStart pos y z := by
    intro y hy z hyz
    by_cases hlk : ∃ l n, nfa.state y = .look l n
    · obtain ⟨l, n, hst⟩ := hlk
      have hcy : nfa.isCaptureState y = false := by simp [NFA.isCaptureState, hst]
      have hyids : y ∈ (startState0 nfa nfa.startUnanchored st).decode.ids := by
        rw [hids]; exact List.mem_filter.mpr ⟨hy, by simpa using hcy⟩
      have hN := (hneed l).mpr ⟨y, hyids, n, hst⟩
      have hne := isEmpty_false_of_contains _ l hN
      have hLHeq := hLH hne
      unfold NFA.EpsStepL at hyz
      rw [hst] at hyz
      obtain ⟨hc, hzn⟩ := hyz
      have hm := hlh hne y l n hst (by rw [hLHeq]; exact hc)
      rw [NFA.epsStep_iff, hst]
      exact ⟨hm, hzn⟩
    · exact (epsStepL_nolook nfa input.haystack input.haystackStart pos _ y z
        (fun l n h => hlk ⟨l, n, h⟩)).mp hyz
  have hreach := epsReachL_toTrue nfa input.haystack input.haystackStart pos _ new hcl hag ((hnew x).mp hxn)
    ((hnew _).mpr (.refl _ (fun h => h)))
  by_cases hne : nfa.startAnchored = nfa.startUnanchored
  · rw [hne]; exact hreach.toPath
  · obtain ⟨hsu, hpst, hap, hpsu, hrest⟩ := hpre hne
    have hpe : (nfa.state nfa.prefixState).isEpsilon = false := by rw [hpst]; rfl
    have h1' := (isPrefixState_false_iff nfa x hne).mp (hnp hne)
    rcases prefix_closure_true nfa input.haystack input.haystackStart pos _ _ _ _ x hsu hpe hreach with h | h | h
    · exact absurd h h1'.1
    · exact absurd h h1'.2
    · exact h.toPath

/-- A start state after a transition at `k`, no match recorded, and a prefilter that finds no candidate from `k` (and skips
only what no match starts at): no match at all. `jump_none` with the facts of `Rep` at `k` and `next`'s seeds: every NFA state
the byte moves reach is in the start closure, which holds under the look-behind facts only, so a thread that started before
`k` and is alive at `k + 1` is a thread a fresh start at `k + 1` has. -/
theorem step_start_none (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) (hj : j.isStart = true)
    (hU : dfa.UStart (dfa.getCachedState c j)) (hm : mat = none)
    (hf : anch = false) (p : Util.Prefilter) (hskip : PrefilterSkipsH p input (dfa.nfa.StartsH input))
    (hnone : p.find input.haystack ⟨k, input.end⟩ = none) :
    FwdPost dfa.nfa input none := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  subst hm
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨-, -, hjn⟩ := hnext
  obtain ⟨-, -, b', hcl, -, hT⟩ := hjn hq
  have hS := hrep.ok
  obtain ⟨st, hst⟩ := hU
  have hTU : succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) (.u8 b') =
      startState0 dfa.nfa dfa.nfa.startUnanchored st := by rw [← hT]; exact hst
  generalize hSg : dfa.getCachedState c sid = S at hrep hTU hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hUS : (startState0 dfa.nfa dfa.nfa.startUnanchored st).isMatch = false :=
    ustart_nomatch dfa.nfa _ hN.hwf hN.hsz ⟨st, rfl⟩
  have hM' : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch = false := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb, heq.2.1, hTU]; exact hUS
  have hidsN : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.decode.ids =
      (startState0 dfa.nfa dfa.nfa.startUnanchored st).decode.ids := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb, heq.1, hTU]
  obtain ⟨hC, hX⟩ := next_start_facts dfa.nfa dfa.config.getMatchKind input anch k S none th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hrev hN.hkind hv hk hnew hnew rfl hrep hM'
  rw [hb] at hX
  -- the look-behind facts of the start state hold at `k + 1` (the byte before it is the byte at `k`)
  have hq' : dfa.nfa.lookSetAny.containsWordUnicode = true → input.haystack[k]! < 0x80 := by
    intro hw
    by_cases hn : input.haystack[k]! < 0x80
    · exact hn
    · have h80 : (0x80 : UInt8) ≤ input.haystack[k]! := by
        rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hn; omega
      have := hN.hquit hw _ h80
      rw [hq] at this; exact absurd this (by decide)
  have hhs : input.haystackStart ≤ k := Nat.le_trans hv.hs_le hrep.pos_range.1
  have hfl := next_flags dfa.nfa dfa.config.getMatchKind input.haystack k S (SparseSets.new dfa.nfa.states.size) {}
    hN.hrev hksz
  rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb] at hfl
  have hsound := behindLook_sound dfa.nfa input k hN.hsum hN.hrev hhs hksz hq'
  rw [hb] at hsound
  have hlh : (startState0 dfa.nfa dfa.nfa.startUnanchored st).lookNeed.isEmpty = false → ∀ q l n,
      dfa.nfa.state q = .look l n →
      (startState0 dfa.nfa dfa.nfa.startUnanchored st).lookHave.contains l = true →
      dfa.nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true := by
    intro hne q l n hql hc
    have hne' : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).lookNeed.isEmpty = false := by
      rw [heq.2.2.2.1, hTU]; exact hne
    obtain ⟨-, -, hLH⟩ := hfl hne'
    obtain ⟨-, -, hag⟩ := heq.2.2.2.2 hne'
    have hlA := hN.hsum q l n hql
    have := hag l hlA
    rw [hLH, hTU] at this
    apply hsound q l n hql
    rw [this]; exact hc
  have hne_of : dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := by
    intro heq'
    have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr heq'
    rw [← hanch] at this; rw [hf] at this; exact absurd this (by decide)
  have hskip0 := hskip k hrep.pos_range.1 hrep.pos_range.2
  rw [hnone] at hskip0
  dsimp only at hskip0
  have hrs : rs = none := by
    rcases hrep.record with ⟨-, h⟩ | ⟨r, p, e, h, -⟩
    · exact h
    · cases h
  have hnoM : ∀ pid s e, ¬ dfa.nfa.InputMatchH input pid s e := by
    intro pid s e hm'
    by_cases hs : k ≤ s
    · exact hskip0 s hs ⟨pid, e, hm'⟩
    · have hanch' := NFA.anch_start hv hno hN.hsa hanch hm'
      by_cases hek : e < k
      · obtain ⟨r, hr, -⟩ := hrep.accounted pid s e hm' hek
        rw [hrs] at hr; cases hr
      · obtain ⟨hs1, hend, hacc⟩ := hm'
        rw [hno] at hacc
        obtain ⟨q, hqc, p1, hu, hcond⟩ := match_cut'' dfa.nfa input pid s e k (by omega) (by omega) hend hacc
        rcases hrep.covers s q hs1 (by omega) hanch' hqc p1 hu with ⟨s', hmem, -⟩ | ⟨r, hr, -⟩
        · have hqR : q ∈ recomp dfa.nfa S (unitAt input.haystack k) := by
            have : q ∈ th.map (·.1) := List.mem_map.mpr ⟨(q, s'), hmem, rfl⟩
            rw [← hrep.ids] at this
            exact (List.mem_filter.mp this).1
          rcases hcond with hmq | ⟨y, m, pid', hst', hp, hm''⟩
          · have := hC q hqR
            rw [hmq] at this
            exact absurd this (by decide)
          · obtain ⟨x, hxc, hreachx, hpx⟩ := path_first_nc' dfa.nfa input.haystack input.haystackStart
              (behindLook dfa.nfa b) (y, k + 1) (m, e) hp (by simp [NFA.isCaptureState, hm''])
            have hxids := hX (q, s') hmem y x hst' hreachx hxc
            rw [hidsN] at hxids
            have hqnp : dfa.nfa.isPrefixState q = false := by
              have : q ∈ (recomp dfa.nfa S (unitAt input.haystack k)).filter
                  (fun q => !dfa.nfa.isPrefixState q && !dfa.nfa.isCaptureState q) := by
                rw [hrep.ids]; exact List.mem_map.mpr ⟨(q, s'), hmem, rfl⟩
              have h2 := (List.mem_filter.mp this).2
              simp at h2; exact h2.1
            have hqlt := (recomp_blocks dfa.nfa S (unitAt input.haystack k) hN.hwf hN.hsz hS).2.1 q hqR
            have hynp := succ_not_prefix dfa.nfa q y hN.hpre hne_of hqlt hqnp (step_mem_succs _ _ _ _ _ _ _ hst')
            have hylt := hN.hwf.succs_lt q hqlt y (step_mem_succs _ _ _ _ _ _ _ hst')
            have hfresh := ustart_ids_fresh dfa.nfa input (k + 1) st hN.hwf hN.hsz hN.hpre hlh x hxids
              (fun hne => epsReachL_nonprefix dfa.nfa _ hN.hwf hN.hpre hne hreachx hylt hynp)
            have hacc' : NFA.AcceptsFrom dfa.nfa input.haystack input.haystackStart dfa.nfa.startAnchored pid' (k + 1) e :=
              ⟨m, hfresh.trans hpx, hm''⟩
            exact hskip0 (k + 1) (by omega) ⟨pid', e, by have := hrep.pos_range.1; omega, hend, by rw [hno]; exact hacc'⟩
        · rw [hrs] at hr; cases hr
  refine ⟨fun _ => by simpa [NFA.HalfSpecH] using hnoM, ?_⟩
  simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
  rintro ⟨pid, s, e, h⟩
  exact hnoM pid s e h

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_start_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_start_none

/-! ## P20.17n4: the prefilter's jump over a quit byte (session 432)

`step_start_jump`: after a transition at `k` to a start state with no match recorded, the prefilter's candidate `span.start > k`.
With the candidate at `k + 1` the state the transition reached has `Rep` at `k + 1` (`step_rep_w`: the byte at `k + 1` is ASCII
under a Unicode word look, `hq'`'s first conjunct), and `jump_rep_univ` at `k + 1` finishes. With it past `k + 1` (the byte at
`k + 1` may be a quit byte: no `Rep` at `k + 1`), `start_jump_nomatch` (`step_start_none`'s argument up to a bound) shows that no
match starts before the candidate and `startRep` gives `Rep` there, as `jump_rep` does. No lean-regex file is followed. -/

/-- `step_rep` with the byte at `k + 1` asked only to be ASCII when the NFA has a Unicode word look (`hq1`), not to be outside the
quit set: the proof is `step_rep`'s (`next_rep`'s `hq` is all it reads of the byte at `k + 1`). -/
theorem step_rep_w (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false)
    (hq1 : dfa.nfa.lookSetAny.containsWordUnicode = true → k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80) :
    ∃ th rs, Rep dfa.nfa input anch (k + 1) (dfa.getCachedState c j)
      (if j.isMatch then some (HalfMatch.new (dfa.matchPattern c j 0) k) else mat) th rs := by
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨hjok, -, hjn⟩ := hnext
  obtain ⟨hjq, hju, b', hcl, hqb', hT⟩ := hjn hq
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  have hS := hrep.ok
  generalize hSg : dfa.getCachedState c sid = S at hrep hT hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  have hq' : dfa.nfa.lookSetAny.containsWordUnicode = true →
      input.haystack[k]! < 0x80 ∧ (k + 1 < input.haystack.size → input.haystack[k + 1]! < 0x80) := by
    intro hw
    have h80 : ∀ x : UInt8, dfa.quitset.contains x = false → x < 0x80 := by
      intro x hx
      by_cases hn : x < 0x80
      · exact hn
      · have h80 : (0x80 : UInt8) ≤ x := by
          rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hn; omega
        have := hN.hquit hw x h80
        rw [hx] at this; exact absurd this (by decide)
    exact ⟨h80 _ hq, hq1 hw⟩
  obtain ⟨-, -, -, th', rs', hrep'⟩ := next_rep dfa.nfa dfa.config.getMatchKind input anch k _ mat th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hN.hkind hv hno hN.hsa hanch hk hq'
    hnew hnew rfl hrep
  rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz] at hrep'
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hrep' hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hTok : (dfa.getCachedState c j).Ok dfa.nfa := by
    rw [hT]; exact next_ok _ _ _ _ hN.hwf hN.hsz hS
  have hjm : j.isMatch = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch := by
    have h := Bool.eq_iff_iff.mpr hjok.2.2.1
    rw [hT] at h
    rw [h, heq.2.1]
  have hpat : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = true →
      dfa.matchPattern c j 0 = (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).matchPattern 0 := by
    intro hm
    unfold DFA.matchPattern
    by_cases h1 : (dfa.patternLen == 1) = true
    · simp only [h1, ↓reduceIte]
      have hr' := hrep'.record
      simp only [hm, ↓reduceIte] at hr'
      rcases hr' with ⟨h, -⟩ | ⟨r, p, e, hme, -, hIM, -⟩
      · exact absurd h (by simp)
      · have hp : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).matchPattern 0 = p := by
          exact congrArg HalfMatch.pattern (Option.some.inj hme)
        simp only [NFA.InputMatchH, hno] at hIM
        have := hN.hpid _ _ _ _ _ hIM.2.2
        rw [hp]
        exact (pid_zero p (by have := beq_iff_eq.mp h1; omega)).symm
    · have h1' : (dfa.patternLen == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      rw [hT]
      obtain ⟨hm1, hP1⟩ := succ_match dfa.nfa dfa.config.getMatchKind S (.u8 b) hN.hwf hN.hsz hN.hkind hS
      obtain ⟨-, hP2⟩ := succ_match dfa.nfa dfa.config.getMatchKind S (.u8 b') hN.hwf hN.hsz hN.hkind hS
      have hrc : recomp dfa.nfa S (.u8 b) = recomp dfa.nfa S (.u8 b') :=
        recomp_congr dfa.nfa S S (.u8 b) (.u8 b') hN.hsum hS rfl rfl (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
          (Or.inr ⟨b, b', rfl, rfl, hab⟩)
      rw [hm1] at hm
      obtain ⟨m, hmf⟩ := Option.isSome_iff_exists.mp hm
      have hms := List.find?_some hmf
      obtain ⟨pid, hpid⟩ : ∃ pid, dfa.nfa.state m = .match pid := by
        revert hms
        simp only [NFA.isMatchState]
        cases dfa.nfa.state m <;> simp
      rw [hP1 m pid hmf hpid, hP2 m pid (hrc ▸ hmf) hpid]
  have hr := rep_equiv dfa.nfa input anch (k + 1) _ _ _ th' rs' hN.hsum hN.hrev hTok (by rw [hT]; exact heq) hrep'
  refine ⟨th', rs', ?_⟩
  rw [hjm]
  by_cases hm : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).isMatch = true
  · simp only [hm, ↓reduceIte, hpat hm] at hr ⊢; exact hr
  · simp only [hm] at hr ⊢; exact hr

/-- The core of `step_start_none` with the prefilter's skip only up to a bound `B` (`hskip0`, past `k + 1`): after a transition at
`k` to a start state, no match recorded, every match starts at `B` or later (a thread of an earlier start that is alive at
`k + 1` is a fresh start at `k + 1`, which `hskip0` excludes: `step_start_none`'s argument, whose conclusion is `B` the end). -/
theorem start_jump_nomatch (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) (hU : dfa.UStart (dfa.getCachedState c j)) (hm : mat = none)
    (hf : anch = false) (B : Nat) (hB : k + 1 < B)
    (hskip0 : ∀ p, k ≤ p → p < B → ¬ dfa.nfa.StartsH input p) :
    ∀ pid s e, dfa.nfa.InputMatchH input pid s e → B ≤ s := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  subst hm
  obtain ⟨th, rs, hrep⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  obtain ⟨-, -, hjn⟩ := hnext
  obtain ⟨-, -, b', hcl, -, hT⟩ := hjn hq
  have hS := hrep.ok
  obtain ⟨st, hst⟩ := hU
  have hTU : succState dfa.nfa dfa.config.getMatchKind (dfa.getCachedState c sid) (.u8 b') =
      startState0 dfa.nfa dfa.nfa.startUnanchored st := by rw [← hT]; exact hst
  generalize hSg : dfa.getCachedState c sid = S at hrep hTU hS
  have hnew : (SparseSet.new dfa.nfa.states.size).Wf dfa.nfa.states.size := (sparseSet_new_wf _ hN.hsz).1
  obtain ⟨b, hb⟩ : ∃ b, input.haystack[k]! = b := ⟨_, rfl⟩
  rw [hb] at hcl
  have hab : dfa.nfa.ByteEquiv b b' :=
    hN.hbyte b b' (byteClassesFromNfa_refines dfa.config dfa.nfa dfa.quitset b b'
      (by rw [← hN.hdfa.2.2.2.1]; exact hcl.symm))
  have heq := next_class dfa.nfa dfa.config.getMatchKind S b b' hN.hwf hN.hsum hN.hrev hS hab
  have hUS : (startState0 dfa.nfa dfa.nfa.startUnanchored st).isMatch = false :=
    ustart_nomatch dfa.nfa _ hN.hwf hN.hsz ⟨st, rfl⟩
  have hM' : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.isMatch = false := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb, heq.2.1, hTU]; exact hUS
  have hidsN : (next dfa.nfa dfa.config.getMatchKind (SparseSets.new dfa.nfa.states.size) {} S
      (unitAt input.haystack k) StateBuilderEmpty.new).1.toState.decode.ids =
      (startState0 dfa.nfa dfa.nfa.startUnanchored st).decode.ids := by
    rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb, heq.1, hTU]
  obtain ⟨hC, hX⟩ := next_start_facts dfa.nfa dfa.config.getMatchKind input anch k S none th rs
    (SparseSets.new dfa.nfa.states.size) {} hN.hwf hN.hsz hN.hpre hN.hrev hN.hkind hv hk hnew hnew rfl hrep hM'
  rw [hb] at hX
  -- the look-behind facts of the start state hold at `k + 1` (the byte before it is the byte at `k`)
  have hq' : dfa.nfa.lookSetAny.containsWordUnicode = true → input.haystack[k]! < 0x80 := by
    intro hw
    by_cases hn : input.haystack[k]! < 0x80
    · exact hn
    · have h80 : (0x80 : UInt8) ≤ input.haystack[k]! := by
        rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hn; omega
      have := hN.hquit hw _ h80
      rw [hq] at this; exact absurd this (by decide)
  have hhs : input.haystackStart ≤ k := Nat.le_trans hv.hs_le hrep.pos_range.1
  have hfl := next_flags dfa.nfa dfa.config.getMatchKind input.haystack k S (SparseSets.new dfa.nfa.states.size) {}
    hN.hrev hksz
  rw [next_scratch _ _ _ _ _ _ hN.hwf hN.hsz hS hnew hnew rfl, unitAt_eq _ _ hksz, hb] at hfl
  have hsound := behindLook_sound dfa.nfa input k hN.hsum hN.hrev hhs hksz hq'
  rw [hb] at hsound
  have hlh : (startState0 dfa.nfa dfa.nfa.startUnanchored st).lookNeed.isEmpty = false → ∀ q l n,
      dfa.nfa.state q = .look l n →
      (startState0 dfa.nfa dfa.nfa.startUnanchored st).lookHave.contains l = true →
      dfa.nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true := by
    intro hne q l n hql hc
    have hne' : (succState dfa.nfa dfa.config.getMatchKind S (.u8 b)).lookNeed.isEmpty = false := by
      rw [heq.2.2.2.1, hTU]; exact hne
    obtain ⟨-, -, hLH⟩ := hfl hne'
    obtain ⟨-, -, hag⟩ := heq.2.2.2.2 hne'
    have hlA := hN.hsum q l n hql
    have := hag l hlA
    rw [hLH, hTU] at this
    apply hsound q l n hql
    rw [this]; exact hc
  have hne_of : dfa.nfa.startAnchored ≠ dfa.nfa.startUnanchored := by
    intro heq'
    have : dfa.nfa.isAlwaysStartAnchored = true := (stateID_beq_iff _ _).mpr heq'
    rw [← hanch] at this; rw [hf] at this; exact absurd this (by decide)
  have hrs : rs = none := by
    rcases hrep.record with ⟨-, h⟩ | ⟨r, p, e, h, -⟩
    · exact h
    · cases h
  intro pid s e hm'
  refine Nat.le_of_not_lt (fun hsB => ?_)
  · by_cases hs : k ≤ s
    · exact hskip0 s hs hsB ⟨pid, e, hm'⟩
    · have hanch' := NFA.anch_start hv hno hN.hsa hanch hm'
      by_cases hek : e < k
      · obtain ⟨r, hr, -⟩ := hrep.accounted pid s e hm' hek
        rw [hrs] at hr; cases hr
      · obtain ⟨hs1, hend, hacc⟩ := hm'
        rw [hno] at hacc
        obtain ⟨q, hqc, p1, hu, hcond⟩ := match_cut'' dfa.nfa input pid s e k (by omega) (by omega) hend hacc
        rcases hrep.covers s q hs1 (by omega) hanch' hqc p1 hu with ⟨s', hmem, -⟩ | ⟨r, hr, -⟩
        · have hqR : q ∈ recomp dfa.nfa S (unitAt input.haystack k) := by
            have : q ∈ th.map (·.1) := List.mem_map.mpr ⟨(q, s'), hmem, rfl⟩
            rw [← hrep.ids] at this
            exact (List.mem_filter.mp this).1
          rcases hcond with hmq | ⟨y, m, pid', hst', hp, hm''⟩
          · have := hC q hqR
            rw [hmq] at this
            exact absurd this (by decide)
          · obtain ⟨x, hxc, hreachx, hpx⟩ := path_first_nc' dfa.nfa input.haystack input.haystackStart
              (behindLook dfa.nfa b) (y, k + 1) (m, e) hp (by simp [NFA.isCaptureState, hm''])
            have hxids := hX (q, s') hmem y x hst' hreachx hxc
            rw [hidsN] at hxids
            have hqnp : dfa.nfa.isPrefixState q = false := by
              have : q ∈ (recomp dfa.nfa S (unitAt input.haystack k)).filter
                  (fun q => !dfa.nfa.isPrefixState q && !dfa.nfa.isCaptureState q) := by
                rw [hrep.ids]; exact List.mem_map.mpr ⟨(q, s'), hmem, rfl⟩
              have h2 := (List.mem_filter.mp this).2
              simp at h2; exact h2.1
            have hqlt := (recomp_blocks dfa.nfa S (unitAt input.haystack k) hN.hwf hN.hsz hS).2.1 q hqR
            have hynp := succ_not_prefix dfa.nfa q y hN.hpre hne_of hqlt hqnp (step_mem_succs _ _ _ _ _ _ _ hst')
            have hylt := hN.hwf.succs_lt q hqlt y (step_mem_succs _ _ _ _ _ _ _ hst')
            have hfresh := ustart_ids_fresh dfa.nfa input (k + 1) st hN.hwf hN.hsz hN.hpre hlh x hxids
              (fun hne => epsReachL_nonprefix dfa.nfa _ hN.hwf hN.hpre hne hreachx hylt hynp)
            have hacc' : NFA.AcceptsFrom dfa.nfa input.haystack input.haystackStart dfa.nfa.startAnchored pid' (k + 1) e :=
              ⟨m, hfresh.trans hpx, hm''⟩
            exact hskip0 (k + 1) (by omega) hB ⟨pid', e, by have := hrep.pos_range.1; omega, hend, by rw [hno]; exact hacc'⟩
        · rw [hrs] at hr; cases hr

/-- The prefilter's jump from a start-tagged state at `k`, over a quit byte at `k + 1` (the fourth cell: `Contract.out` `jump-loop`,
`\bzz` on `x z y C3 sp z z`: the jump from 2 to 5, the answer `some 7`): `Rep` at the candidate, from `FwdInv` at `k` and the
transition, as `jump_rep_univ` gets it from `Rep` at `k + 1`. -/
theorem step_start_jump (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid j : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no)
    (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hk : k < input.end)
    (hinv : FwdInv dfa input anch c sid k mat)
    (hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j)
    (hq : dfa.quitset.contains input.haystack[k]! = false) (hj : j.isStart = true)
    (hU : dfa.UStart (dfa.getCachedState c j)) (hm : mat = none)
    (hf : anch = false) (p : Util.Prefilter) (span : Span) (S2 : State)
    (hskip : PrefilterSkipsH p input (dfa.nfa.StartsH input))
    (hfind : p.find input.haystack ⟨k, input.end⟩ = some span) (hjump : k < span.start) (hle : span.start ≤ input.end)
    (hS2 : (dfa.nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = dfa.getCachedState c j) ∨
      S2 = startState0 dfa.nfa dfa.nfa.startUnanchored
        (startOfLB dfa.nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind))
    (hq' : dfa.nfa.lookSetAny.containsWordUnicode = true →
      (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
      (dfa.nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < span.start →
        input.haystack[span.start - 1]! < 0x80)) :
    ∃ th rs, Rep dfa.nfa input anch span.start S2 none th rs := by
  have hksz : k < input.haystack.size := Nat.lt_of_lt_of_le hk hv.end_le
  subst hm
  obtain ⟨th0, rs0, hrep0⟩ := hinv.rep ⟨hv, hno⟩ (fun _ => hq)
  have hpos0 := hrep0.pos_range
  have hjok := hnext.1
  obtain ⟨st, hst⟩ := hU
  have hskip0 : ∀ p, k ≤ p → p < span.start → ¬ dfa.nfa.StartsH input p := by
    have h := hskip k hpos0.1 hpos0.2
    rw [hfind] at h
    exact h.2
  obtain ⟨st', hS2'⟩ : ∃ st', S2 = startState0 dfa.nfa dfa.nfa.startUnanchored st' := by
    rcases hS2 with ⟨-, rfl⟩ | h
    · exact ⟨st, hst⟩
    · exact ⟨_, h⟩
  by_cases hc1 : span.start = k + 1
  · -- the candidate is `k + 1`: `Rep` at `k + 1` for the state the transition reached (the byte at `k + 1` is ASCII under
    -- a Unicode word look, `hq'`), then `jump_rep_univ`
    have hjm : j.isMatch = false := by
      cases h : j.isMatch
      · rfl
      · have := hjok.2.2.1.mp h
        rw [ustart_nomatch dfa.nfa _ hN.hwf hN.hsz ⟨st, hst⟩] at this
        exact absurd this (by decide)
    obtain ⟨th, rs, hrep1⟩ := step_rep_w dfa input anch c sid j k none hN hv hno hanch hk hinv hnext hq
      (fun hw h => by have := (hq' hw).1; rw [hc1] at this; exact this h)
    simp only [hjm, Bool.false_eq_true, ↓reduceIte] at hrep1
    exact jump_rep_univ dfa.nfa input anch p k (k + 1) (dfa.getCachedState c j) S2 th rs span hN.hwf hN.hsz hN.hpre
      hN.hsum hN.hpl hN.hrev hv hno hN.hsa hanch hskip hpos0.1 (by omega) ⟨by omega, Nat.le_refl _⟩ hrep1 ⟨st, hst⟩
      hfind (by omega) hle hS2 hq'
  · -- the candidate is past `k + 1`: no match starts before it
    have hB : k + 1 < span.start := by omega
    have hnoM := start_jump_nomatch dfa input anch c sid j k none hN hv hno hanch hk hinv hnext hq ⟨st, hst⟩ rfl hf
      span.start hB hskip0
    have hsl : dfa.nfa.startUnanchored.asUsize < dfa.nfa.states.size := hN.hwf.unanchored_lt
    have hnw := (sparseSet_new_wf dfa.nfa.states.size hN.hsz).1
    have hlook2 : LookOk dfa.nfa input span.start S2 := by
      by_cases huni : dfa.nfa.lookSetPrefixAny.isEmpty = true
      · have := (startBuilder_universal dfa.nfa st' st' hN.hwf hN.hsz hN.hpl huni).1
        intro hne
        rw [hS2', this] at hne
        cases hne
      · rcases hS2 with ⟨h, -⟩ | h
        · exact absurd h huni
        · have hset : input.setStart span.start = { input with span := { input.span with start := span.start } } := by
            have hc : (input.span.end ≤ input.haystack.size && span.start ≤ input.span.end + 1) = true := by
              have := hv.end_le
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨this, by have h2 : input.end = input.span.end := rfl; omega⟩
            simp only [Input.setStart, Input.setSpan, hc, ↓reduceIte]
          rw [hset] at h
          have hv' : ({ input with span := { input.span with start := span.start } } : Input).ValidH :=
            ⟨hv.end_le, by have := hv.hs_le; show input.haystackStart ≤ span.start; omega, hv.size_lt, hv.noEnd⟩
          rw [h]
          exact start_look dfa.nfa { input with span := { input.span with start := span.start } } dfa.nfa.startUnanchored {}
            (SparseSet.new dfa.nfa.states.size) hN.hwf hN.hsz hN.hsum hN.hrev hv' (by show span.start ≤ input.end; exact hle)
            hsl hnw rfl (fun hw => ⟨(hq' hw).1, (hq' hw).2 (by simpa using huni)⟩)
    have hk2 : input.start ≤ span.start ∧ span.start ≤ input.end := ⟨by omega, hle⟩
    have hold : ∀ s q, input.start ≤ s → s < span.start → dfa.nfa.isCaptureState q = false →
        NFA.Path dfa.nfa input.haystack input.haystackStart (dfa.nfa.startAnchored, s) (q, span.start) →
        dfa.nfa.Useful input q span.start → False := by
      intro s q hs1 hs2 _ hp hu
      obtain ⟨pid, e, he, m, hp2, hm⟩ := hu
      have hm' : dfa.nfa.InputMatchH input pid s e := ⟨hs1, he, by rw [hno]; exact ⟨m, hp.trans hp2, hm⟩⟩
      have := hnoM pid s e hm'
      omega
    have hacc : ∀ pid s e, dfa.nfa.InputMatchH input pid s e → span.start ≤ e := by
      intro pid s e hm
      have := hnoM pid s e hm
      have := hm.start_le
      omega
    obtain ⟨th2, hth2⟩ := startRep dfa.nfa input anch span.start st' hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hv hno hN.hsa
      hanch hk2 (by rw [← hS2']; exact hlook2) hold hacc
    exact ⟨th2, none, by rw [hS2']; exact hth2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.step_start_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_start_jump

/-! ## P20.17o1: the entry (session 434)

`start_dead_post`: `startRep` at `input.start` with the dead state, whose `LookOk` is vacuous (`dead_lookNeed`), then
`rep_post_dead`. `entry_jump_rep`: `jump_rep_univ`'s proof with the start state's facts in place of `Rep` at `input.start`: no
`Rep` at the old position is read, the prefilter's skip (`PrefilterSkipsH` at `input.start` and `hfind`) gives `hold` and
`hacc` for `startRep` at `span.start` directly. No lean-regex file is followed. -/

/-- The loop's entry in the dead ID (an always-anchored NFA whose start closure is empty): no match, whatever the byte at
`input.start` is (the dead state's `LookOk` is empty: `startBuilder_rep` is not needed, and its `hq` is what a quit byte
there denies). -/
theorem start_dead_post (dfa : DFA) (input : Input) (anch : Bool) (hN : FwdNfa dfa) (hv : input.ValidH)
    (hno : input.anchored = .no) (hanch : anch = dfa.nfa.isAlwaysStartAnchored) (hse : input.start ≤ input.end)
    (hd : startState0 dfa.nfa dfa.nfa.startUnanchored
      (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind) = State.dead) :
    FwdPost dfa.nfa input none := by
  obtain ⟨th, hth⟩ := startRep dfa.nfa input anch input.start
    (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind) hN.hwf hN.hsz hN.hpre hN.hsum hN.hrev hv hno
    hN.hsa hanch ⟨Nat.le_refl _, hse⟩
    (by rw [hd]; intro h; rw [dead_lookNeed] at h; cases h)
    (fun s q hs1 hs2 => by omega)
    (fun pid s e hm => Nat.le_trans hm.1 hm.start_le)
  rw [hd] at hth
  exact rep_post_dead dfa.nfa input anch input.start none th none hN.hsa hanch hv hno hth

/-- info: 'Leangrep.RegexAutomata.Hybrid.start_dead_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_dead_post


/-- The same at the entry (`findFwdImp`'s first prefilter call): `Rep` at the first candidate from the start state of the search,
without `Rep` at `input.start` (`startBuilder_rep` needs the byte at `input.start` to be no quit byte: `Contract.out` `jump-entry`,
`\bzz` on `C3 sp z z`: the first candidate is 2, the answer `some 4`). -/
theorem entry_jump_rep (dfa : DFA) (input : Input) (anch : Bool) (p : Util.Prefilter) (span : Span) (S S2 : State)
    (hN : FwdNfa dfa) (hv : input.ValidH) (hno : input.anchored = .no) (hanch : anch = dfa.nfa.isAlwaysStartAnchored)
    (hse : input.start ≤ input.end) (hf : anch = false)
    (hskip : PrefilterSkipsH p input (dfa.nfa.StartsH input))
    (hS : S = startState0 dfa.nfa dfa.nfa.startUnanchored
      (startOfLB dfa.nfa (Util.Start.Config.fromInputForward input).lookBehind))
    (hfind : p.find input.haystack ⟨input.start, input.end⟩ = some span) (hjump : input.start ≤ span.start)
    (hle : span.start ≤ input.end)
    (hS2 : (dfa.nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = S) ∨
      S2 = startState0 dfa.nfa dfa.nfa.startUnanchored
        (startOfLB dfa.nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind))
    (hq' : dfa.nfa.lookSetAny.containsWordUnicode = true →
      (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
      (dfa.nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < span.start →
        input.haystack[span.start - 1]! < 0x80)) :
    ∃ th rs, Rep dfa.nfa input anch span.start S2 none th rs := by
  have _ := hf
  have hwf := hN.hwf
  have hsz := hN.hsz
  have hsl : dfa.nfa.startUnanchored.asUsize < dfa.nfa.states.size := hwf.unanchored_lt
  have hnw := (sparseSet_new_wf dfa.nfa.states.size hsz).1
  have hskip0 : ∀ q, input.start ≤ q → q < span.start → ¬ dfa.nfa.StartsH input q := by
    have h := hskip input.start (Nat.le_refl _) hse
    rw [hfind] at h
    exact h.2
  obtain ⟨st', hS2'⟩ : ∃ st', S2 = startState0 dfa.nfa dfa.nfa.startUnanchored st' := by
    rcases hS2 with ⟨-, rfl⟩ | h
    · exact ⟨_, hS⟩
    · exact ⟨_, h⟩
  have hlook2 : LookOk dfa.nfa input span.start S2 := by
    by_cases huni : dfa.nfa.lookSetPrefixAny.isEmpty = true
    · have := (startBuilder_universal dfa.nfa st' st' hwf hsz hN.hpl huni).1
      intro hne
      rw [hS2', this] at hne
      cases hne
    · rcases hS2 with ⟨h, -⟩ | h
      · exact absurd h huni
      · have hset : input.setStart span.start = { input with span := { input.span with start := span.start } } := by
          have hc : (input.span.end ≤ input.haystack.size && span.start ≤ input.span.end + 1) = true := by
            have := hv.end_le
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨this, by have h2 : input.end = input.span.end := rfl; omega⟩
          simp only [Input.setStart, Input.setSpan, hc, ↓reduceIte]
        rw [hset] at h
        have hv' : ({ input with span := { input.span with start := span.start } } : Input).ValidH :=
          ⟨hv.end_le, by have := hv.hs_le; show input.haystackStart ≤ span.start; omega, hv.size_lt, hv.noEnd⟩
        rw [h]
        exact start_look dfa.nfa { input with span := { input.span with start := span.start } } dfa.nfa.startUnanchored {}
          (SparseSet.new dfa.nfa.states.size) hwf hsz hN.hsum hN.hrev hv' (by show span.start ≤ input.end; exact hle) hsl hnw rfl
          (fun hw => ⟨(hq' hw).1, (hq' hw).2 (by simpa using huni)⟩)
  have hk2 : input.start ≤ span.start ∧ span.start ≤ input.end := ⟨hjump, hle⟩
  have hold : ∀ s q, input.start ≤ s → s < span.start → dfa.nfa.isCaptureState q = false →
      NFA.Path dfa.nfa input.haystack input.haystackStart (dfa.nfa.startAnchored, s) (q, span.start) →
      dfa.nfa.Useful input q span.start → False := by
    intro s q hs1 hs2 _ hp hu
    obtain ⟨pid, e, he, m, hp2, hm⟩ := hu
    have hm' : dfa.nfa.InputMatchH input pid s e := ⟨hs1, he, by rw [hno]; exact ⟨m, hp.trans hp2, hm⟩⟩
    exact hskip0 s hs1 hs2 ⟨pid, e, hm'⟩
  have hacc : ∀ pid s e, dfa.nfa.InputMatchH input pid s e → span.start ≤ e := by
    intro pid s e hm
    refine Nat.le_of_not_lt (fun hlt => ?_)
    have hse' := hm.start_le
    exact hskip0 s hm.1 (by omega) ⟨pid, e, hm⟩
  obtain ⟨th2, hth2⟩ := startRep dfa.nfa input anch span.start st' hwf hsz hN.hpre hN.hsum hN.hrev hv hno hN.hsa hanch hk2
    (by rw [← hS2']; exact hlook2) hold hacc
  exact ⟨th2, none, by rw [hS2']; exact hth2⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.entry_jump_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry_jump_rep

theorem fwdOut_new (dfa : DFA) (hdfa : dfa.Wf) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) : FwdOut dfa (Cache.new dfa) := by
  obtain ⟨h1, -, h3⟩ := Cache.new_ok dfa hdfa hsz
  exact ⟨h1, h3 _⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.fwdOut_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fwdOut_new

end Leangrep.RegexAutomata.Hybrid

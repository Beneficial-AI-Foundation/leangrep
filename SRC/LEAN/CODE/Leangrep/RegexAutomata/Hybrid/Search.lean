import CODE.Leangrep.RegexAutomata.Hybrid.Dfa
import CODE.Leangrep.RegexAutomata.Util.Empty

/-!
Port of `regex-automata-0.4.15/src/hybrid/search.rs` (`find_fwd`, `find_rev`, `init_fwd`,
`init_rev`, `eoi_fwd`, `eoi_rev`, `prefilter_restart`, `gave_up`), and the two searches of
`hybrid::dfa::DFA` (`hybrid/dfa.rs`: `try_search_fwd` `:589`, `try_search_rev` `:790`), which
live here, in namespace `DFA`, because they need `find_fwd` and `find_rev` (as in
`Dfa/Search.lean`). Not ported: the overlapping searches (D-031).

Deliberate differences from Rust:
- `find_fwd_imp` and `find_rev_imp` unroll their inner loop four times; here one transition is
  made per step (`scanFwd` and `scanRev`, pure functions of the cache that follow the table
  while the state is untagged and the transition known). The states visited and the result
  are the same. So is the search progress the cache keeps for `try_clear_cache`: Rust calls
  `search_update` only before a `next_state` (in a tagged state, or for a transition the
  unrolled loop found unknown) and so does the port, immediately before each call of
  `DFA.nextState` and nowhere else; `search_start` and `search_finish` are where Rust has
  them (none on a path that returns an error, and none when a prefilter finds nothing before
  the search begins). `fwdLoop` calls `scanFwdFast`, the same loop as `scanFwd` with the two
  lookups it makes (`DFA.nextStateUntagged`, `ByteClasses.get`) written out, which is faster;
  `scanFwd` stays as its specification, total, and `LeangrepProofs` proves them equal (P13.32).
- The searches run in `LazyM MatchError` (`ExceptT MatchError (StateM Cache)`): a give-up or
  a quit returns the cache the search built, as Rust's `&mut Cache` does (D-031).
- `earliest` is a run-time argument (Rust passes a constant to get two copies of the loop).
- The loops of `find_fwd_imp` and `find_rev_imp` are explicit recursion (`fwdLoop`/`fwdAfter`,
  `revLoop`/`revAfter`), not `while`/`repeat`: Lean compiles those with a closure for each
  trip round the loop, which cost 40 allocations in a search of a few bytes and made the lazy
  DFA slower than the PikeVM on short matches (P17.5). The states visited and the results are
  the same.
- Reverse searches honour `Input.haystackStart` (P12R.3, as `Dfa/Search.lean`): the end of
  input of a reverse search is the window's start, `eoiRev` reports a match there at that
  offset, and a quit byte before the span is a position in the backing array.
- The prefilter is the one in the DFA's `Config` (Rust's `get_prefilter`), as in Rust.
- The end of input is `min input.haystackEnd hay.size` (PLAN.md P21.20; Rust's haystack is the slice up to
  its end): `eoiFwd` and `fwdFinishRO` read no byte at or past it, and `trySearchFwd` and `trySearchRev` search the
  input itself (`DFA.endInput`), not its cut, unless the regex can match the empty string in UTF-8 mode, the span
  ends past the end or the prefilter is not local (`Util.Prefilter.Choice.isLocal`). Both answer alike
  (`LeangrepProofs/RegexAutomata/Hybrid/SearchEnd.lean`).
- Rust's debug assertions are not ported. Its unreachable case, an unknown ID after a
  transition was computed, is a panic that says why.
- `@[inline]` (P18.3a) on what one search calls once or a few times: here `step`, `initFwd`,
  `initRev`, `fwdFinish`, `findFwd` and `trySearchFwd`; in `Hybrid/Dfa.lean` the cache's
  `searchStart`, `searchUpdate` and `searchFinish`, `getCachedStartId`, `nextState`,
  `nextEoiState`, `startState`, `startStateForward`, `startStateReverse`, `matchPattern`,
  `patternLen` and `SearchProgress.len`; the eight accessors of `LazyStateID`; `Input`'s six
  getters and `HalfMatch.new`; `ByteClasses.get` and `ByteSet.isEmpty`;
  `Start.Config.fromInputForward`; `LookSet.isEmpty`. Called and not inlined, a helper in `LazyM`
  returns its result in an `Except` in a pair with the cache, and an accessor is a call into
  another module's object file. No definition changes.
- Not Rust's (PLAN.md P21.4): the forward search on a cache it only reads (`fwdLoopRO`, `fwdAfterRO`,
  `fwdFinishRO`, `fwdStartRO`), which stops where `findFwdImp` would write the cache or fail and says where
  (`FwdRO`), so that `resumeFwd` goes on from there; `findFwdImpFast` is the two together and is
  `findFwdImp` (`LeangrepProofs/RegexAutomata/Hybrid/SearchRO.lean`, `findFwdImpFast_eq`). A caller that
  searches many windows of one haystack writes the counters of the finished searches once
  (`addSearched`). Nothing in Rust corresponds: there the cache is written in place.
- `findFwd` (`find_fwd`) runs `findFwdImpFast`, not `findFwdImp` (PLAN.md P21.18): the match is kept as
  a state and an offset, with no `some (HalfMatch ..)` built for each byte read in a match state. The
  two are equal (`findFwdImpFast_eq`); `findFwd` is defined after `findFwdImpFast`, which it calls.
- `fwdAfter`, `revLoop` and `revAfter` take a proof of the position's bound (`«at» < input.end`,
  `input.start ≤ «at»`), and `scanRev` stops at `pos ≤ lo` (Rust: `at == start`), so that the
  loops end by a measure (PLAN.md P19.12); `findRevImp` tests `start < end` where Rust tests
  `start != end` (its one caller has `start ≤ end`).
-/
namespace Leangrep.RegexAutomata.Hybrid

namespace Search

/-- `gave_up`. -/
def gaveUp (offset : Nat) : MatchError := MatchError.gaveUp offset

/-- `dfa.next_state(cache, sid, byte).map_err(|_| gave_up(at))`. -/
@[inline]
def step (dfa : DFA) (sid : LazyStateID) (byte : UInt8) («at» : Nat) :
    LazyM MatchError LazyStateID :=
  ExceptT.adapt (fun _ => gaveUp «at») (dfa.nextState sid byte)

/-- `init_fwd`. -/
@[inline]
def initFwd (dfa : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  dfa.startStateForward input

/-- `init_rev`. -/
@[inline]
def initRev (dfa : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  dfa.startStateReverse input

/-- `eoi_fwd`: one more transition, on the byte after the span or on end of input. -/
def eoiFwd (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    LazyM MatchError (LazyStateID × Option HalfMatch) := do
  let sp := input.getSpan
  let hay := input.haystack
  let eoi := min input.haystackEnd hay.size
  if h : sp.end < eoi then
    let b := hay[sp.end]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
    let sid ← step dfa sid b sp.end
    if sid.isMatch then
      return (sid, some (HalfMatch.new (dfa.matchPattern (← get) sid 0) sp.end))
    else if sid.isQuit then
      throw (MatchError.quit b sp.end)
    return (sid, mat)
  else
    let sid ← ExceptT.adapt (fun _ => gaveUp eoi) (dfa.nextEoiState sid)
    if sid.isMatch then
      return (sid, some (HalfMatch.new (dfa.matchPattern (← get) sid 0) eoi))
    -- The end-of-input transition never leads to a quit state.
    return (sid, mat)

/-- `eoi_rev`: one more transition, on the byte before the span or on end of input. The end
of input is the logical start of the haystack, `input.haystackStart` (P12R.3; 0 in Rust). -/
def eoiRev (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    LazyM MatchError (LazyStateID × Option HalfMatch) := do
  let sp := input.getSpan
  if sp.start > input.haystackStart then
    let byte := input.haystack[sp.start - 1]!
    let sid ← step dfa sid byte sp.start
    if sid.isMatch then
      return (sid, some (HalfMatch.new (dfa.matchPattern (← get) sid 0) sp.start))
    else if sid.isQuit then
      throw (MatchError.quit byte (sp.start - 1))
    return (sid, mat)
  else
    let sid ← ExceptT.adapt (fun _ => gaveUp sp.start) (dfa.nextEoiState sid)
    if sid.isMatch then
      return (sid, some (HalfMatch.new (dfa.matchPattern (← get) sid 0) input.haystackStart))
    return (sid, mat)

/-- `prefilter_restart`: the start state of a search that begins at `«at»`, for a pattern
whose start state depends on the byte before the start (look-around in its prefix). It is
always correct to call this and not always necessary: with no such look-around the one start
state serves every position. -/
def prefilterRestart (dfa : DFA) (input : Input) («at» : Nat) : LazyM MatchError LazyStateID :=
  initFwd dfa (input.setStart «at»)

/-- Where `scanFwd` or `scanRev` stopped. With `stopped`, the transition from `prev` on the
byte at `pos` gave the tagged (possibly unknown) `next`. Without it the span ran out: `pos` is
the end of a forward scan and the start of a reverse one, and `next` is the untagged state
after the last byte. -/
structure Scan where
  pos : Nat
  prev : LazyStateID
  next : LazyStateID
  stopped : Bool
  deriving Inhabited

/-- Follow the table forward from `pos` while the state is untagged and its transition is
known: the part of `find_fwd_imp`'s unrolled loop that needs no write to the cache. -/
def scanFwd (dfa : DFA) (cache : @& Cache) (hay : @& ByteArray) (stop : Nat)
    (pos : Nat) (sid : LazyStateID) : Scan :=
  if pos < stop then
    let nxt := dfa.nextStateUntagged cache sid hay[pos]!
    if nxt.isTagged then { pos, prev := sid, next := nxt, stopped := true }
    else scanFwd dfa cache hay stop (pos + 1) nxt
  else { pos, prev := sid, next := sid, stopped := false }
termination_by stop - pos
decreasing_by omega

/-- `scanFwd` with the two lookups it makes written out: `DFA.nextStateUntagged` is
`cache.trans[sid.asUsizeUnchecked + (dfa.classes.get byte).toNat]!`, `ByteClasses.get` is
`classes[byte.toNat]!` and `LazyStateID.isTagged` is `val.toNat > MAX`. It takes the two tables, not the
`DFA` and the `Cache`, so that the loop's only calls are the three array reads. Equal to `scanFwd`
(`LeangrepProofs/RegexAutomata/Hybrid/Search.lean`, `scanFwdFast_eq`); the lookups, not inlined, were 37 to
55% of the lazy DFA's cases (PLAN.md P13.32). -/
def scanFwdFast (classes : @& ByteArray) (trans : @& Array LazyStateID) (hay : @& ByteArray)
    (stop : Nat) (pos : Nat) (sid : LazyStateID) : Scan :=
  if pos < stop then
    let nxt := trans[sid.val.toNat + (classes[hay[pos]!.toNat]!).toNat]!
    if nxt.val.toNat > LazyStateID.MAX then { pos, prev := sid, next := nxt, stopped := true }
    else scanFwdFast classes trans hay stop (pos + 1) nxt
  else { pos, prev := sid, next := sid, stopped := false }
termination_by stop - pos
decreasing_by omega

/-- A stopped forward scan stopped inside `[pos, stop)`: what makes `fwdLoop` end. -/
private theorem scanFwdFast_stopped (classes : ByteArray) (trans : Array LazyStateID)
    (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID)
    (h : (scanFwdFast classes trans hay stop pos sid).stopped = true) :
    pos ≤ (scanFwdFast classes trans hay stop pos sid).pos ∧
      (scanFwdFast classes trans hay stop pos sid).pos < stop := by
  rw [scanFwdFast] at h ⊢
  split
  · rename_i hlt
    dsimp only
    split
    · exact ⟨Nat.le_refl _, hlt⟩
    · rename_i htag
      simp only [hlt, ↓reduceIte, htag] at h
      have := scanFwdFast_stopped classes trans hay stop (pos + 1) _ h
      omega
  · rename_i hlt
    simp [hlt] at h
termination_by stop - pos

/-- `scanFwd`, backward from `pos` down to `lo`. Rust stops at `at == start`; `pos ≤ lo` is the
same for the callers, which start at `lo` or above (`revLoop`), and makes the loop end. -/
def scanRev (dfa : DFA) (cache : @& Cache) (hay : @& ByteArray) (lo : Nat)
    (pos : Nat) (sid : LazyStateID) : Scan :=
  let nxt := dfa.nextStateUntagged cache sid hay[pos]!
  if nxt.isTagged then { pos, prev := sid, next := nxt, stopped := true }
  else if pos ≤ lo then { pos, prev := sid, next := nxt, stopped := false }
  else scanRev dfa cache hay lo (pos - 1) nxt
termination_by pos

/-- A reverse scan from `pos ≥ lo` stops in `[lo, pos]`: what makes `revLoop` end. -/
private theorem scanRev_pos (dfa : DFA) (cache : Cache) (hay : ByteArray) (lo pos : Nat)
    (sid : LazyStateID) (h : lo ≤ pos) :
    lo ≤ (scanRev dfa cache hay lo pos sid).pos ∧ (scanRev dfa cache hay lo pos sid).pos ≤ pos := by
  rw [scanRev]
  split
  · exact ⟨h, Nat.le_refl _⟩
  · split
    · exact ⟨h, Nat.le_refl _⟩
    · have := scanRev_pos dfa cache hay lo (pos - 1) (dfa.nextStateUntagged cache sid hay[pos]!)
        (by omega)
      omega
termination_by pos

/-- The end of `find_fwd_imp`: the transition on the end of input, then the search is over. -/
@[inline]
def fwdFinish (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    LazyM MatchError (Option HalfMatch) := do
  let (_, last) ← eoiFwd dfa input sid mat
  Cache.searchFinish input.end
  return last

mutual
/-- The loop of `find_fwd_imp` (`while at < input.end`), first half: advance `at` and `sid` by
one transition (following the table while the state is untagged and the transition known).
It is explicit recursion and not a `while`, which Lean compiles with a closure for each trip
round the loop (`repeatM.erased`): a search of a few bytes made 40 allocations (P17.5). -/
def fwdLoop (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest universalStart : Bool)
    («at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) : LazyM MatchError (Option HalfMatch) := do
  if hat : «at» < input.end then
    let hay := input.haystack
    if sid.isTagged then
      Cache.searchUpdate «at»
      let sid ← step dfa sid hay[«at»]! «at»
      fwdAfter dfa input pre earliest universalStart «at» sid mat hat
    else
      let cache ← get
      let scan := scanFwdFast dfa.classes.classes cache.trans hay input.end «at» sid
      if hstop : !scan.stopped then
        fwdFinish dfa input scan.next mat
      else
        have hscan := scanFwdFast_stopped dfa.classes.classes cache.trans input.haystack input.end
          «at» sid (by simpa using hstop)
        if scan.next.isUnknown then
          -- A transition never taken: compute it (and cache it).
          Cache.searchUpdate scan.pos
          let sid ← step dfa scan.prev hay[scan.pos]! scan.pos
          fwdAfter dfa input pre earliest universalStart scan.pos sid mat hscan.2
        else
          fwdAfter dfa input pre earliest universalStart scan.pos scan.next mat hscan.2
  else fwdFinish dfa input sid mat
termination_by (input.end - «at», 1)
decreasing_by all_goals (simp only [Prod.lex_def, true_and]; omega)

/-- Second half of the loop: act on a tagged state (a start state may jump to the prefilter's
next candidate, a match state records the match, a dead state ends the search, a quit state is
an error), then the next byte. -/
def fwdAfter (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest universalStart : Bool)
    («at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (_hat : «at» < input.end) :
    LazyM MatchError (Option HalfMatch) := do
  let hay := input.haystack
  if sid.isTagged then
    if sid.isStart then
      match pre with
      | none => fwdLoop dfa input pre earliest universalStart («at» + 1) sid mat
      | some p =>
        match p.find hay ⟨«at», input.end⟩ with
        | none =>
          Cache.searchFinish input.end
          return mat
        | some span =>
          -- Jump to the candidate and skip the `at += 1`, but only if the prefilter made
          -- progress: a start state with a self-loop would otherwise never advance.
          if span.start > «at» then
            let sid ← if !universalStart then prefilterRestart dfa input span.start else pure sid
            fwdLoop dfa input pre earliest universalStart span.start sid mat
          else fwdLoop dfa input pre earliest universalStart («at» + 1) sid mat
    else if sid.isMatch then
      -- Matches are delayed by one byte, so `at` is already the exclusive end of the match.
      let mat := some (HalfMatch.new (dfa.matchPattern (← get) sid 0) «at»)
      if earliest then
        Cache.searchFinish «at»
        return mat
      else fwdLoop dfa input pre earliest universalStart («at» + 1) sid mat
    else if sid.isDead then
      Cache.searchFinish «at»
      return mat
    else if sid.isQuit then
      Cache.searchFinish «at»
      throw (MatchError.quit hay[«at»]! «at»)
    else
      panic! "sid being unknown is a bug" -- unreachable: an unknown transition was computed above
  else fwdLoop dfa input pre earliest universalStart («at» + 1) sid mat
termination_by (input.end - «at», 0)
decreasing_by all_goals (simp only [Prod.lex_def]; omega)
end

/-- `find_fwd_imp`: with `pre`, the prefilter runs once before the loop and again each time
the search is in a start state (a start state is tagged only under
`specialize_start_states`). -/
def findFwdImp (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) :
    LazyM MatchError (Option HalfMatch) := do
  let hay := input.haystack
  -- See `prefilterRestart`.
  let universalStart := dfa.nfa.lookSetPrefixAny.isEmpty
  let mut sid ← initFwd dfa input
  let mut «at» := input.start
  if let some pre := pre then
    match pre.find hay ⟨«at», input.end⟩ with
    | none => return none
    | some span =>
      «at» := span.start
      if !universalStart then
        sid ← prefilterRestart dfa input «at»
  Cache.searchStart «at»
  fwdLoop dfa input pre earliest universalStart «at» sid none

/-! ### The forward search on a cache it only reads (PLAN.md Phase 21, step 2)

`fwdLoopRO`, `fwdAfterRO` and `fwdFinishRO` run `fwdLoop`, `fwdAfter` and `fwdFinish` on a cache
they only read, branch by branch. Where `fwdLoop` would compute a transition or a start state, or
meet a quit byte, they stop and say where (`FwdRO.loop`, `.after`, `.restart`): `fwdLoop` goes on
from there (`resumeFwd`), so nothing is searched twice. Where they finish (`FwdRO.done`), the answer
is `fwdLoop`'s and the cache `fwdLoop` leaves is the one given with its two counters moved
(`bytesSearched`, `progress`). The match is kept as its state and offset (`matSid`, `matAt`: 0 for
none, `n + 1` for a match ending at `n`), so that a byte read in a match state builds nothing, and
made into a `HalfMatch` once (`matOf`), at the end or at a stop. `upd` is the position of the last
`Cache.searchUpdate` `fwdLoop` would have made: `fwdFinish` and `prefilterRestart` write without
one, and a write may clear the cache, which reads the search's progress (`Lazy.tryClearCache`).
`findFwdImpFast` is `findFwdImp` by them (`findFwdImpFast_eq`, `LeangrepProofs`). -/

/-- `dfa.nextState` without a write: the table's entry, unknown for a transition not computed. -/
@[inline]
def nextStateRO (dfa : DFA) (cache : @& Cache) (sid : LazyStateID) (byte : UInt8) : LazyStateID :=
  cache.trans[sid.asUsizeUntagged + (dfa.classes.get byte).toNat]!

/-- An unknown ID: what the read-only lookups give where `findFwdImp` would write or fail. -/
@[inline]
def unknownRO : LazyStateID := LazyStateID.newUnchecked LazyStateID.MASK_UNKNOWN

/-- `dfa.startState` without a write: the start state when the cache has it, else an unknown
ID (a start state not computed, a quit look-behind byte, an anchored mode the DFA lacks). -/
@[inline]
def startStateRO (dfa : DFA) (cache : @& Cache) (config : Util.Start.Config) : LazyStateID :=
  let anchored := config.getAnchored
  match config.getLookBehind with
  | some byte =>
    if !dfa.quitset.isEmpty && dfa.quitset.contains byte then unknownRO
    else match dfa.getCachedStartId cache anchored (dfa.startMap.get byte) with
      | .ok sid => sid
      | .error _ => unknownRO
  | none =>
    match dfa.getCachedStartId cache anchored Util.Start.Start.text with
    | .ok sid => sid
    | .error _ => unknownRO

/-- The match the read-only loops keep, as `fwdAfter` would have built it. -/
@[inline]
def matOf (dfa : DFA) (cache : @& Cache) (matSid : LazyStateID) (matAt : Nat) : Option HalfMatch :=
  if matAt = 0 then none else some (HalfMatch.new (dfa.matchPattern cache matSid 0) (matAt - 1))

/-- What the read-only loops found. -/
inductive FwdRO where
  /-- The search finished at `fin`, with the match `matOf dfa cache matSid matAt`. -/
  | done (fin : Nat) (matSid : LazyStateID) (matAt : Nat)
  /-- `fwdLoop` from `«at»` in `sid` with the match `mat` writes the cache or fails. -/
  | loop («at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (upd : Nat)
  /-- `fwdAfter` at `«at»` in `sid` (a quit state) fails. -/
  | after («at» : Nat) (sid : LazyStateID) (mat : Option HalfMatch) (upd : Nat)
  /-- The prefilter's candidate at `«at»` needs a start state the cache does not have. -/
  | restart («at» : Nat) (mat : Option HalfMatch) (upd : Nat)
  deriving Inhabited

/-- `fwdFinish` without a write. A stop resumes `fwdLoop` at `input.end`, which is `fwdFinish`. -/
@[inline]
def fwdFinishRO (dfa : DFA) (cache : @& Cache) (input : Input) (sid : LazyStateID)
    (matSid : LazyStateID) (matAt upd : Nat) : FwdRO :=
  let sp := input.getSpan
  let hay := input.haystack
  let eoi := min input.haystackEnd hay.size
  if sp.end < eoi then
    let nxt := nextStateRO dfa cache sid hay[sp.end]!
    if nxt.isUnknown || nxt.isQuit then .loop input.end sid (matOf dfa cache matSid matAt) upd
    else if nxt.isMatch then .done input.end nxt (sp.end + 1)
    else .done input.end matSid matAt
  else
    let nxt := cache.trans[sid.asUsizeUntagged + dfa.classes.eoi.asUsize]!
    if nxt.isUnknown then .loop input.end sid (matOf dfa cache matSid matAt) upd
    else if nxt.isMatch then .done input.end nxt (eoi + 1)
    else .done input.end matSid matAt

mutual
/-- `fwdLoop` without a write. -/
def fwdLoopRO (dfa : DFA) (cache : @& Cache) (input : Input) (pre : Option Util.Prefilter)
    (earliest universalStart : Bool) («at» : Nat) (sid : LazyStateID) (matSid : LazyStateID)
    (matAt upd : Nat) : FwdRO :=
  if hat : «at» < input.end then
    let hay := input.haystack
    if sid.isTagged then
      let nxt := nextStateRO dfa cache sid hay[«at»]!
      if nxt.isUnknown then .loop «at» sid (matOf dfa cache matSid matAt) upd
      else fwdAfterRO dfa cache input pre earliest universalStart «at» nxt matSid matAt «at» hat
    else
      let scan := scanFwdFast dfa.classes.classes cache.trans hay input.end «at» sid
      if hstop : !scan.stopped then
        fwdFinishRO dfa cache input scan.next matSid matAt upd
      else
        have hscan := scanFwdFast_stopped dfa.classes.classes cache.trans input.haystack input.end
          «at» sid (by simpa using hstop)
        if scan.next.isUnknown then .loop scan.pos scan.prev (matOf dfa cache matSid matAt) upd
        else fwdAfterRO dfa cache input pre earliest universalStart scan.pos scan.next matSid matAt upd
          hscan.2
  else fwdFinishRO dfa cache input sid matSid matAt upd
termination_by (input.end - «at», 1)
decreasing_by all_goals (simp only [Prod.lex_def, true_and]; omega)

/-- `fwdAfter` without a write. -/
def fwdAfterRO (dfa : DFA) (cache : @& Cache) (input : Input) (pre : Option Util.Prefilter)
    (earliest universalStart : Bool) («at» : Nat) (sid : LazyStateID) (matSid : LazyStateID)
    (matAt upd : Nat) (_hat : «at» < input.end) : FwdRO :=
  let hay := input.haystack
  if sid.isTagged then
    if sid.isStart then
      match pre with
      | none => fwdLoopRO dfa cache input pre earliest universalStart («at» + 1) sid matSid matAt upd
      | some p =>
        match p.find hay ⟨«at», input.end⟩ with
        | none => .done input.end matSid matAt
        | some span =>
          if span.start > «at» then
            if !universalStart then
              let sid := startStateRO dfa cache
                (Util.Start.Config.fromInputForward (input.setStart span.start))
              if sid.isUnknown then .restart span.start (matOf dfa cache matSid matAt) upd
              else fwdLoopRO dfa cache input pre earliest universalStart span.start sid matSid matAt upd
            else fwdLoopRO dfa cache input pre earliest universalStart span.start sid matSid matAt upd
          else fwdLoopRO dfa cache input pre earliest universalStart («at» + 1) sid matSid matAt upd
    else if sid.isMatch then
      if earliest then .done «at» sid («at» + 1)
      else fwdLoopRO dfa cache input pre earliest universalStart («at» + 1) sid sid («at» + 1) upd
    else if sid.isDead then .done «at» matSid matAt
    else .after «at» sid (matOf dfa cache matSid matAt) upd
  else fwdLoopRO dfa cache input pre earliest universalStart («at» + 1) sid matSid matAt upd
termination_by (input.end - «at», 0)
decreasing_by all_goals (simp only [Prod.lex_def]; omega)
end

/-- `fwdLoop` from where the read-only loops stopped (`FwdRO.loop`, `.after`, `.restart`), on
the cache with the search's progress at `upd`. `.done` is not a stop: its answer is returned (its
match read from the state, not from an argument: a cache held beside the state would make the
resumed search's first write copy its tables). -/
def resumeFwd (dfa : DFA) (input : Input) (pre : Option Util.Prefilter)
    (earliest universalStart : Bool) : FwdRO → LazyM MatchError (Option HalfMatch)
  | .done fin matSid matAt => do
    Cache.searchFinish fin
    return matOf dfa (← get) matSid matAt
  | .loop «at» sid mat upd => do
    Cache.searchUpdate upd
    fwdLoop dfa input pre earliest universalStart «at» sid mat
  | .after «at» sid mat upd => do
    Cache.searchUpdate upd
    if hat : «at» < input.end then fwdAfter dfa input pre earliest universalStart «at» sid mat hat
    else fwdLoop dfa input pre earliest universalStart «at» sid mat
  | .restart «at» mat upd => do
    Cache.searchUpdate upd
    let sid ← prefilterRestart dfa input «at»
    fwdLoop dfa input pre earliest universalStart «at» sid mat

/-- Where `findFwdImp` begins, read from the cache without a write. -/
inductive FwdStart where
  /-- The start state is not in the cache: `findFwdImp` from the start. -/
  | fresh
  /-- The prefilter finds nothing: no match, and no counter is written. -/
  | nothing
  /-- The prefilter's first candidate, at `at0`, needs a start state the cache does not have. -/
  | restart (at0 : Nat)
  /-- The loops begin at `at0` in `sid`. -/
  | loop (at0 : Nat) (sid : LazyStateID)
  deriving Inhabited

/-- `findFwdImp`'s first half (`initFwd`, the prefilter's first candidate, `prefilterRestart`) on a
cache it only reads. -/
@[inline]
def fwdStartRO (dfa : DFA) (cache : @& Cache) (input : Input) (pre : Option Util.Prefilter) : FwdStart :=
  let sid := startStateRO dfa cache (Util.Start.Config.fromInputForward input)
  if sid.isUnknown then .fresh else
  match pre with
  | none => .loop input.start sid
  | some p =>
    match p.find input.haystack ⟨input.start, input.end⟩ with
    | none => .nothing
    | some span =>
      if !dfa.nfa.lookSetPrefixAny.isEmpty then
        let sid := startStateRO dfa cache (Util.Start.Config.fromInputForward (input.setStart span.start))
        if sid.isUnknown then .restart span.start else .loop span.start sid
      else .loop span.start sid

/-- `findFwdImp` by the read-only loops: they search until they finish or stop, and `fwdLoop` goes
on from a stop. Equal to `findFwdImp` (`findFwdImpFast_eq`). -/
def findFwdImpFast (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) (earliest : Bool) :
    LazyM MatchError (Option HalfMatch) := do
  let cache ← get
  let universalStart := dfa.nfa.lookSetPrefixAny.isEmpty
  match fwdStartRO dfa cache input pre with
  | .fresh => findFwdImp dfa input pre earliest
  | .nothing => return none
  | .restart at0 =>
    let sid ← prefilterRestart dfa input at0
    Cache.searchStart at0
    fwdLoop dfa input pre earliest universalStart at0 sid none
  | .loop at0 sid =>
    Cache.searchStart at0
    resumeFwd dfa input pre earliest universalStart
      (fwdLoopRO dfa cache input pre earliest universalStart at0 sid unknownRO 0 at0)

/-- `find_fwd`: the end of the leftmost match (or the earliest one seen), if any. An anchored
search has no prefilter. -/
@[inline]
def findFwd (dfa : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) :=
  if input.isDone then pure none
  else
    let pre := if input.getAnchored.isAnchored then none else dfa.config.getPrefilter
    findFwdImpFast dfa input pre input.getEarliest

/-- The counters `k` finished searches write, at once: what is left of a search in progress is
counted (as `Cache.searchStart` does), then the `n` bytes they searched, and no search is in
progress. `Cache.searchStart s` and `Cache.searchFinish f` in turn are `addSearched` of `f - s`
(`addSearched_start_finish`), and two writes are one (`addSearched_add`). -/
@[inline]
def addSearched (c : Cache) (n : Nat) : Cache :=
  let bytes := match c.progress with
    | some p => c.bytesSearched + p.len
    | none => c.bytesSearched
  { c with bytesSearched := bytes + n, progress := none }

/-- The end of `find_rev_imp`. -/
def revFinish (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
    LazyM MatchError (Option HalfMatch) := do
  Cache.searchFinish input.start
  return (← eoiRev dfa input sid mat).2

mutual
/-- The loop of `find_rev_imp`, first half (explicit recursion, as `fwdLoop`). -/
def revLoop (dfa : DFA) (input : Input) (earliest : Bool) («at» : Nat) (sid : LazyStateID)
    (mat : Option HalfMatch) (hat : input.start ≤ «at») : LazyM MatchError (Option HalfMatch) := do
  let hay := input.haystack
  if sid.isTagged then
    Cache.searchUpdate «at»
    let sid ← step dfa sid hay[«at»]! «at»
    revAfter dfa input earliest «at» sid mat hat
  else
    let cache ← get
    let scan := scanRev dfa cache hay input.start «at» sid
    have hscan := scanRev_pos dfa cache input.haystack input.start «at» sid hat
    if !scan.stopped then
      revFinish dfa input scan.next mat
    else if scan.next.isUnknown then
      Cache.searchUpdate scan.pos
      let sid ← step dfa scan.prev hay[scan.pos]! scan.pos
      revAfter dfa input earliest scan.pos sid mat hscan.1
    else
      revAfter dfa input earliest scan.pos scan.next mat hscan.1
termination_by («at», 1)
decreasing_by all_goals (simp only [Prod.lex_def, true_and]; omega)

def revAfter (dfa : DFA) (input : Input) (earliest : Bool) («at» : Nat) (sid : LazyStateID)
    (mat : Option HalfMatch) (hat : input.start ≤ «at») : LazyM MatchError (Option HalfMatch) := do
  let hay := input.haystack
  let next (mat : Option HalfMatch) : LazyM MatchError (Option HalfMatch) :=
    if hstart : «at» = input.start then revFinish dfa input sid mat
    else revLoop dfa input earliest («at» - 1) sid mat (by omega)
  if sid.isTagged then
    if sid.isStart then next mat
    else if sid.isMatch then
      -- The start of a match is inclusive: one past the byte just read.
      let mat := some (HalfMatch.new (dfa.matchPattern (← get) sid 0) («at» + 1))
      if earliest then
        Cache.searchFinish «at»
        return mat
      else next mat
    else if sid.isDead then
      Cache.searchFinish «at»
      return mat
    else if sid.isQuit then
      Cache.searchFinish «at»
      throw (MatchError.quit hay[«at»]! «at»)
    else
      panic! "sid being unknown is a bug" -- unreachable: an unknown transition was computed above
  else next mat
termination_by («at», 0)
decreasing_by all_goals (simp only [Prod.lex_def]; omega)
end

/-- `find_rev_imp`. -/
def findRevImp (dfa : DFA) (input : Input) (earliest : Bool) :
    LazyM MatchError (Option HalfMatch) := do
  let sid ← initRev dfa input
  -- The loop below cannot search an empty span. `findRev` calls this only with
  -- `input.start ≤ input.end`, so `<` here is Rust's `!=`.
  if hse : input.start < input.end then
    Cache.searchStart (input.end - 1)
    revLoop dfa input earliest (input.end - 1) sid none (by omega)
  else
    return (← eoiRev dfa input sid none).2

/-- `find_rev`: the start of the leftmost match found going backwards, if any. -/
def findRev (dfa : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) :=
  if input.isDone then pure none
  else findRevImp dfa input input.getEarliest

end Search

namespace DFA

/-- The input `trySearchFwd` and `trySearchRev` search: the input itself, whose end the search reads (`eoiFwd`,
`fwdFinishRO`, `Start.Config.fromInputReverse`), or its cut (`Input.toEnd`, a copy when an end is below the
haystack's size) where the search would read past the end: in UTF-8 mode for a regex that can match the empty
string (`skipSplits` reads `Input.isCharBoundary` of the haystack), for a span that ends past the end (no valid input
does; `Hybrid.Regex.trySearch` builds its reverse search from the forward match's end, which no theorem bounds), and
for a prefilter that is not local (`Util.Prefilter.Choice.isLocal`). The two answer alike (`LeangrepProofs/RegexAutomata/Hybrid/SearchEnd.lean`,
`DFA.trySearchFwd_cut`, `DFA.trySearchRev_cut`). -/
@[inline] def endInput (self : DFA) (input : Input) : Input :=
  if self.nfa.hasEmpty && self.nfa.isUtf8 || input.haystackEnd < input.end ||
      !Util.Prefilter.isLocalOpt self.config.getPrefilter input.haystack then
    input.toEnd
  else input

-- ponytail: the cut stays for a regex that can match the empty string in UTF-8 mode and for a malformed prefilter;
-- `isCharBoundary` reading the end, and a proof that `Finder.new` builds a local finder, would take it away.

/-- `try_search_fwd`: the end of a match, skipping empty matches that split a code point when
the NFA is in UTF-8 mode and can match the empty string. Errors: a quit byte, a give-up, an
anchored mode the DFA does not support. The cache is returned by `LazyM.runOn` either way. -/
@[inline]
def trySearchFwd (self : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) := do
  let input := self.endInput input
  let utf8empty := self.nfa.hasEmpty && self.nfa.isUtf8
  let some hm ← Search.findFwd self input | return none
  if !utf8empty then return some hm
  Util.Empty.skipSplitsFwd (m := StateM Cache) input hm hm.offset fun input => do
    return (← Search.findFwd self input).map fun hm => (hm, hm.offset)

/-- `try_search_rev`: the start of a match, searching backwards from the end of the span. -/
def trySearchRev (self : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) := do
  let input := self.endInput input
  let utf8empty := self.nfa.hasEmpty && self.nfa.isUtf8
  let some hm ← Search.findRev self input | return none
  if !utf8empty then return some hm
  Util.Empty.skipSplitsRev (m := StateM Cache) input hm hm.offset fun input => do
    return (← Search.findRev self input).map fun hm => (hm, hm.offset)

end DFA

end Leangrep.RegexAutomata.Hybrid

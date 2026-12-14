import CODE.Leangrep.Searcher.Sink

/-!
Port of `ripgrep/crates/searcher/src/searcher/core.rs`: the line-oriented search loop shared by
every strategy (positions and line counting, the fast candidate path and the line-by-line
path, invert, context, passthru, binary detection, maximum match count, begin and finish).

Deliberate differences from Rust:
- `Core` is a value; its methods run in `CoreM`, a state monad over the core with
  `SinkError` exceptions over the searcher's monad. A sink error or a matcher error (its
  `ToString` message) is thrown, which is Rust's `?`.
- Definitions come in dependency order, not Rust's order: Lean needs a definition before its
  use.
- Rust slices `&buf[a..b]` before calling the matcher or `lines`; here those calls get
  `buf.extract a b`, a copy (PROGRESS.md "Sub-slice copies"), except the two once per match,
  `&buf[pos..]` in `findByLineFast` and `find`, which use the matcher's windows
  (`findCandidateLineWindow`, `findWindow`; P12.8b) and get positions in `buf`.
- Rust's `while` loops over lines become `for` loops with fuel `buf.size + 1`: each round
  consumes at least one byte, so the fuel never runs out first, and nothing is `partial`.
  `while let Some(line) = stepper.next_match(buf)` is `for line in stepper.matches buf`
  (`Lines.lean`), which holds that fuel.
- `Range` is `Matcher.Match`, as in Rust.
- Rust lends the sink as `&mut`; here it is a value in the core, and a sink call must be its
  only holder, or the printer's output it carries is copied whole on every call (P12.2).
  So `callSink` takes the core apart before the call, and no `let c ← get` is kept past a
  call that reaches the sink: what a sink event needs is read into a value first.
- The matcher's cache (P17.6a, P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's
  `Matcher` owns a pool of caches. Here the core holds one beside the matcher (`cache`), and
  `isMatch`, `shortestMatch`, `find` and the fast path's candidate search run through
  `callMatcher`, which takes the cache out of the core, runs the search on it and puts the one
  that comes back in. Out first, so that the search is the cache's only owner (P12.3's lesson:
  a `Meta.Cache` that another reference holds is copied on its first write). No `let c ← get`
  is kept across such a call. A matcher error is thrown, which loses the state, the cache with
  it: the caller makes a new one (`Core.SearchWorker`).
- `@[inline]` (P18.2a) on the small functions of one line's path: `config`,
  `hasExceededMatchLimit`, `callSink`, `callMatcher`, `setPos`, `incrementCount`, `isMatch`,
  `shortestMatch`, `find`, `countLines`, `binaryStop`, `sinkBreakContext`, `sinkMatched`,
  `sinkContext`. A function in `CoreM` that is called, not inlined, returns its result and the
  core as a pair in an `Except` in the monad's result: three objects for each call, eight calls
  for each sunk line. Inlined, the compiler removes them. No definition changes.
- The batched round (PLAN.md Phase 21, step 2, P21.7; PR-25, A-65; Rust has none): where
  `roundKind` names one (a sink that takes runs, no context, no `--max-count`, no `--passthru`,
  no binary detection by the core, a line terminator that is not NUL),
  `matchByLineFast` runs `round` or `roundInvert`, a recursion whose state is its arguments, in
  place of the loop (`matchByLineFastLoop`: Rust's loop, which every other search still runs).
  The lines come from `Matcher.scanCandidateLines` and go to the sink as runs
  (`Sink.matchedRun`). `LeangrepProofs/Searcher/Core.lean` proves the two equal
  (`Core.matchByLineFast_eq`). Since P21.13 (Phase 21, step 4, A-75) a round also counts lines: it
  carries the core's `lineNumber` and `lastLineCounted` and leaves them as the loop's `countLines`
  does, the line number of a run being its first line's.
-/
namespace Leangrep.Searcher

open Leangrep.Memchr (memchr)
open Leangrep.Matcher (Match LineMatchKind)

/-- What the fast line-by-line path tells its caller. -/
inductive FastMatchResult where
  | «continue»
  | stop
  | switchToSlow
  deriving BEq, Repr

/-- The state of one search. -/
structure Core (M Cache S : Type) where
  searcher : Searcher
  matcher : M
  /-- The matcher's cache (`Matcher.newCache`), kept from search to search and handed back. -/
  cache : Cache
  sink : S
  /-- Whether this core detects binary data itself (the slice strategy); the reader strategy
  leaves it to the line buffer. -/
  binary : Bool
  pos : Nat := 0
  absoluteByteOffset : Nat := 0
  binaryByteOffset : Option Nat := none
  lineNumber : Option Nat
  lastLineCounted : Nat := 0
  lastLineVisited : Nat := 0
  afterContextLeft : Nat := 0
  hasSunk : Bool := false
  hasMatched : Bool := false
  count : Nat := 0

/-- A computation on a search's state, in the searcher's monad `m`. -/
abbrev CoreM (M Cache S : Type) (m : Type → Type) :=
  StateT (Core M Cache S) (ExceptT SinkError m)

namespace Core

variable {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [Matcher M Caps MErr Cache]
  [ToString MErr] [Sink S m]

def new (searcher : Searcher) (matcher : M) (cache : Cache) (sink : S) (binary : Bool) :
    Core M Cache S :=
  { searcher, matcher, cache, sink, binary,
    lineNumber := if searcher.config.lineNumber then some 1 else none }

@[inline]
def config (self : Core M Cache S) : Config := self.searcher.config

@[inline]
def hasExceededMatchLimit (self : Core M Cache S) : Bool :=
  self.config.maxMatches.any (self.count ≥ ·)

def isLineByLineFast (self : Core M Cache S) : Bool := Id.run do
  if self.config.passthru then return false
  if self.config.stopOnNonmatch && self.hasMatched then return false
  if let some lineTerm := Matcher.lineTerminator self.matcher then
    -- Rust works around grep-regex not setting the regex's own line terminator: with NUL,
    -- `(?m:^)` and `(?m:$)` would only see `\n`, so only the slow path (which strips
    -- terminators) is safe.
    if lineTerm.asByte == 0 then return false
    if lineTerm == self.config.lineTerm then return true
  if let some nonMatching := Matcher.nonMatchingBytes self.matcher then
    -- With CRLF only `\n` matters.
    if nonMatching.contains self.config.lineTerm.asByte then return true
  return false

/-- Call a sink method and keep the sink's new value. The core is taken apart first, so that
nothing else holds the sink while the method runs: a printer's sink would otherwise copy all of
its output on every call. -/
@[inline]
def callSink (f : S → Searcher → m (Except SinkError (α × S))) : CoreM M Cache S m α :=
  fun c => match c with
  | { searcher, matcher, cache, sink, binary, pos, absoluteByteOffset, binaryByteOffset,
      lineNumber, lastLineCounted, lastLineVisited, afterContextLeft, hasSunk, hasMatched,
      count } =>
    (ExceptT.mk (f sink searcher)).map fun (a, sink) =>
      (a, { searcher, matcher, cache, sink, binary, pos, absoluteByteOffset, binaryByteOffset,
            lineNumber, lastLineCounted, lastLineVisited, afterContextLeft, hasSunk, hasMatched,
            count })

/-- Run a search of the matcher on the core's cache and keep the cache it returns. The core is
taken apart first, so that nothing else holds the cache while the search runs (see the header).
A matcher error becomes a `SinkError` message; the state, and the cache, are lost with it. -/
@[inline]
def callMatcher (f : M → Cache → Cache × Except MErr α) : CoreM M Cache S m α :=
  fun c => match c with
  | { searcher, matcher, cache, sink, binary, pos, absoluteByteOffset, binaryByteOffset,
      lineNumber, lastLineCounted, lastLineVisited, afterContextLeft, hasSunk, hasMatched,
      count } =>
    match f matcher cache with
    | (cache, .ok a) =>
      pure (a, { searcher, matcher, cache, sink, binary, pos, absoluteByteOffset,
                 binaryByteOffset, lineNumber, lastLineCounted, lastLineVisited,
                 afterContextLeft, hasSunk, hasMatched, count })
    | (_, .error e) => throw (toString e)

@[inline]
def setPos (pos : Nat) : CoreM M Cache S m Unit := modify ({ · with pos })

@[inline]
def incrementCount : CoreM M Cache S m Unit := modify fun c => { c with count := c.count + 1 }

def binaryData (binaryByteOffset : Nat) : CoreM M Cache S m Bool :=
  callSink fun s se => Sink.binaryData s se binaryByteOffset

@[inline]
def isMatch (line : ByteArray) : CoreM M Cache S m Bool := do
  -- Strip the terminator, as line-by-line searching does: `(?m)^$` must not match after it.
  let slice := Lines.withoutTerminator line (← get).config.lineTerm
  callMatcher fun matcher cache => Matcher.isMatch matcher slice cache

@[inline]
private def shortestMatch (slice : ByteArray) : CoreM M Cache S m (Option Nat) := do
  if (← get).hasExceededMatchLimit then return none
  callMatcher fun matcher cache => Matcher.shortestMatch matcher slice cache

/-- The next match in `slice[start..]`, searched as a haystack of its own (Rust passes
`&slice[start..]`), as a range of `slice`: none once the match limit is exceeded, and each
match found is counted. Only the multi-line strategy calls it. -/
@[inline]
def find (slice : ByteArray) (start : Nat) : CoreM M Cache S m (Option Match) := do
  if (← get).hasExceededMatchLimit then return none
  match ← callMatcher fun matcher cache => Matcher.findWindow matcher slice start cache with
  | none => return none
  | some m => incrementCount; return some m

def begin : CoreM M Cache S m Bool := callSink Sink.begin

def finish (byteCount : Nat) (binaryByteOffset : Option Nat) : CoreM M Cache S m Unit :=
  callSink fun s se =>
    (·.map ((), ·)) <$> (Sink.finish s se { byteCount, binaryByteOffset } : m _)

@[inline]
def countLines (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Unit := modify fun c =>
  match c.lineNumber with
  | none => c
  | some n =>
    if c.lastLineCounted ≥ upto then c
    else
      let count := Lines.countRange buf c.config.lineTerm.asByte c.lastLineCounted upto
      { c with lineNumber := some (n + count), lastLineCounted := upto }

/-- Prepare for the next buffer: everything before the context still needed is consumed. -/
def roll (buf : ByteArray) : CoreM M Cache S m Nat := do
  let c ← get
  let consumed :=
    if c.config.maxContext == 0 then buf.size
    else
      -- The start of the before context, but never before the last line visited, which
      -- tells whether a context break is due.
      let contextStart := Lines.preceding buf c.config.lineTerm.asByte c.config.beforeContext
      max contextStart c.lastLineVisited
  countLines buf consumed
  modify fun c => { c with
    absoluteByteOffset := c.absoluteByteOffset + consumed,
    lastLineCounted := 0, lastLineVisited := 0, pos := buf.size - consumed }
  return consumed

/-- Look for the binary byte in `buf[range]`; `true` means the search must stop. -/
def detectBinary (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  let c ← get
  if c.binaryByteOffset.isSome then return c.config.binary.quitByte.isSome
  let some binaryByte := (match c.config.binary with
      | .quit b | .convert b => some b
      | .none => none)
    | return false
  match memchr binaryByte buf range.start range.end with
  | none => return false
  | some offset =>
    -- Read before the sink call, so that `c` does not hold the sink during it.
    let quit := c.config.binary.quitByte.isSome
    modify ({ · with binaryByteOffset := some offset })
    if !(← binaryData offset) then return true
    return quit

/-- Rust's `self.binary && self.detect_binary(buf, range)?`, short-circuiting. -/
@[inline]
def binaryStop (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if (← get).binary then detectBinary buf range else pure false

@[inline]
def sinkBreakContext (startOfLine : Nat) : CoreM M Cache S m Bool := do
  let c ← get
  let isGap := c.lastLineVisited < startOfLine
  let anyContext := c.config.beforeContext > 0 || c.config.afterContext > 0
  if !anyContext || !c.hasSunk || !isGap then return true
  callSink Sink.contextBreak

@[inline]
def sinkMatched (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if ← binaryStop buf range then return false
  if !(← sinkBreakContext range.start) then return false
  countLines buf range.start
  let c ← get
  let mat : SinkMatch := {
    lineTerm := c.config.lineTerm, absoluteByteOffset := c.absoluteByteOffset + range.start,
    lineNumber := c.lineNumber, buffer := buf, bytesRangeInBuffer := range }
  let keepGoing ← callSink fun s se => Sink.matched s se mat
  if !keepGoing then return false
  modify fun c => { c with
    lastLineVisited := range.end, afterContextLeft := c.config.afterContext, hasSunk := true }
  return true

/-- Report `range` of `buf` as a match; only the multi-line strategy calls it, the line-by-line
paths use `sinkMatched` as they go. -/
def matched (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := sinkMatched buf range

/-- The part shared by Rust's `sink_before_context`, `sink_after_context` and
`sink_other_context`. -/
@[inline]
private def sinkContext (buf : ByteArray) (range : Match) (kind : SinkContextKind) :
    CoreM M Cache S m Bool := do
  if ← binaryStop buf range then return false
  countLines buf range.start
  let c ← get
  let ctx : SinkContext := {
    bytes := buf.extract range.start range.end, kind,
    absoluteByteOffset := c.absoluteByteOffset + range.start, lineNumber := c.lineNumber }
  let keepGoing ← callSink fun s se => Sink.context s se ctx
  if !keepGoing then return false
  modify fun c => { c with lastLineVisited := range.end, hasSunk := true }
  return true

private def sinkBeforeContext (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool :=
  sinkContext buf range .before

private def sinkAfterContext (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if !(← sinkContext buf range .after) then return false
  modify fun c => { c with afterContextLeft := c.afterContextLeft - 1 }
  return true

private def sinkOtherContext (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool :=
  sinkContext buf range .other

def beforeContextByLine (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Bool := do
  let c ← get
  if c.config.beforeContext == 0 then return true
  let range := Match.new c.lastLineVisited upto
  if range.isEmpty then return true
  let lineTerm := c.config.lineTerm.asByte
  let start := range.start +
    Lines.preceding (buf.extract range.start range.end) lineTerm (c.config.beforeContext - 1)
  let stepper := LineStep.new lineTerm start range.end
  for line in stepper.matches buf do
    if !(← sinkBreakContext line.start) then return false
    if !(← sinkBeforeContext buf line) then return false
  return true

def afterContextByLine (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Bool := do
  let c ← get
  if c.afterContextLeft == 0 then return true
  let exceededMatchLimit := c.hasExceededMatchLimit
  let invertMatch := c.config.invertMatch
  let stepper := LineStep.new c.config.lineTerm.asByte c.lastLineVisited upto
  for line in stepper.matches buf do
    -- Past the match limit, a matching line still ends the after context as a match.
    let isMatchLine ← if exceededMatchLimit then
        (· != invertMatch) <$> isMatch (buf.extract line.start line.end)
      else pure false
    if isMatchLine then
      let afterContextLeft := (← get).afterContextLeft
      setPos line.end
      if !(← sinkMatched buf line) then return false
      modify ({ · with afterContextLeft := afterContextLeft - 1 })
    else
      if !(← sinkAfterContext buf line) then return false
    if (← get).afterContextLeft == 0 then break
  return true

def otherContextByLine (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Bool := do
  let c ← get
  let stepper := LineStep.new c.config.lineTerm.asByte c.lastLineVisited upto
  for line in stepper.matches buf do
    if !(← sinkOtherContext buf line) then return false
  return true

private def matchByLineSlow (buf : ByteArray) : CoreM M Cache S m Bool := do
  let c ← get
  let stepper := LineStep.new c.config.lineTerm.asByte c.pos buf.size
  for line in stepper.matches buf do
    let c ← get
    if c.hasExceededMatchLimit && !c.config.passthru && c.afterContextLeft == 0 then
      return false
    -- Stripping the terminator keeps `(?m)^$` from matching after it.
    let slice := Lines.withoutTerminator (buf.extract line.start line.end) c.config.lineTerm
    -- Read before the matcher call, so that `c` does not hold the core (and its cache) during it.
    let invertMatch := c.config.invertMatch
    let passthru := c.config.passthru
    let matched := (← shortestMatch slice).isSome
    setPos line.end
    let success := matched != invertMatch
    if success then
      modify ({ · with hasMatched := true })
      incrementCount
      if !(← beforeContextByLine buf line.start) then return false
      if !(← sinkMatched buf line) then return false
    else if (← get).afterContextLeft ≥ 1 then
      if !(← sinkAfterContext buf line) then return false
    else if passthru then
      if !(← sinkOtherContext buf line) then return false
    -- `(← get)`, not `c`: holding `c` past the sink calls above would share the sink.
    if (← get).config.stopOnNonmatch && !success && (← get).hasMatched then return false
  return true

def findByLineFast (buf : ByteArray) : CoreM M Cache S m (Option Match) := do
  -- Read what the loop needs, and let go of the core: `callMatcher` must find the cache alone.
  -- No sink call or match counting happens in the loop, so none of it changes.
  let c ← get
  let lineTerm := c.config.lineTerm.asByte
  let exceeded := c.hasExceededMatchLimit
  let mut pos := c.pos
  for _ in [0:buf.size + 1] do
    if pos ≥ buf.size then break
    if exceeded then return none
    -- Rust's `find_candidate_line(&buf[pos..])`, on a window: no copy of the rest.
    match ← callMatcher fun matcher cache =>
        Matcher.findCandidateLineWindow matcher buf pos cache with
    | none => return none
    | some (.confirmed i) =>
      let line := Lines.locate buf lineTerm (Match.zero i)
      -- A match beyond the end of the buffer is not reported.
      if line.start == buf.size then pos := buf.size
      else return some line
    | some (.candidate i) =>
      let line := Lines.locate buf lineTerm (Match.zero i)
      if ← isMatch (buf.extract line.start line.end) then return some line
      pos := line.end
  return none

def matchByLineFastInvert (buf : ByteArray) : CoreM M Cache S m Bool := do
  let pos := (← get).pos
  let invertMatch ← match ← findByLineFast buf with
    | none => do setPos buf.size; pure (Match.new pos buf.size)
    | some line => do setPos line.end; pure (Match.new pos line.start)
  if invertMatch.isEmpty then return true
  modify ({ · with hasMatched := true })
  if !(← afterContextByLine buf invertMatch.start) then return false
  if !(← beforeContextByLine buf invertMatch.start) then return false
  let stepper :=
    LineStep.new (← get).config.lineTerm.asByte invertMatch.start invertMatch.end
  for line in stepper.matches buf do
    incrementCount
    if !(← sinkMatched buf line) then return false
    if (← get).hasExceededMatchLimit then return false
  return true

/-! ### The batched round (PLAN.md Phase 21, step 2, P21.7)

For a sink that takes runs (`Sink.mayQuit` answers `false`) and the shape `roundKind` names,
`matchByLineFastLoop`'s work on a buffer as a recursion whose state is its arguments. The lines
come from `Matcher.scanCandidateLines`, which keeps its search state from line to line, and lines
that follow one another go to the sink as one run (`Sink.matchedRun`). The fuels are laid out as
the two loops': `fuel` is the rounds `matchByLineFastLoop` has left (one for each line handed
over, or, with `--invert-match`, each run of lines that do not match), `inner` the searches
`findByLineFast` has left; so the recursion is that loop on any matcher, and
`LeangrepProofs/Searcher/Core.lean` proves it for a matcher whose `scanCandidateLines` is the
default body and a sink that keeps the laws of its `mayQuit`. -/

/-- `Lines.locate`'s start of the line that holds `i`. The scan back stops at `ws` when `ws ≤ i`:
`ws` is the start of a line (0, or just after a terminator), so no line that holds `i` starts
before it. -/
@[inline] def lineStartFrom (buf : ByteArray) (lt : UInt8) (ws i : Nat) : Nat :=
  let lo := if ws ≤ i then ws else 0
  match Memchr.memrchr lt buf lo i with
  | some j => j + 1
  | none => lo

/-- `Lines.locate`'s end of the line that starts at `ls` and holds `i`. -/
@[inline] def lineEndAt (buf : ByteArray) (lt : UInt8) (ls i : Nat) : Nat :=
  if i > ls && buf[i - 1]! == lt then i
  else match Memchr.memchr lt buf i with
    | some j => j + 1
    | none => buf.size

/-- What one scan of the round gathers: the run `[start, end)` of `lines` lines that follow one
another, and `left`, the lines it may still take; then what ended it: a line that does not follow
the run (`hasNext`, `[nextStart, nextEnd)`), or a match beyond the buffer's end (`atEnd`). -/
structure RunScan where
  start : Nat
  «end» : Nat
  lines : Nat
  left : Nat
  nextStart : Nat := 0
  nextEnd : Nat := 0
  hasNext : Bool := false
  atEnd : Bool := false

/-- The scan ends at the buffer's end. This and the next three are `runStep`'s record updates, out of
line (`@[noinline]`, P21.10): inlined into `RegexMatcher.coreLines` or `preLines`, an update is taken
apart into a join point's parameters and the record is built again a line; out of line, it is
updated in place. -/
@[noinline] def RunScan.setAtEnd (r : RunScan) : RunScan := { r with atEnd := true }
/-- The line `[ls, le)` is the run's first. -/
@[noinline] def RunScan.first (r : RunScan) (ls le : Nat) : RunScan :=
  { r with start := ls, «end» := le, lines := 1, left := r.left - 1 }
/-- The line that ends at `le` follows the run. -/
@[noinline] def RunScan.extend (r : RunScan) (le : Nat) : RunScan :=
  { r with «end» := le, lines := r.lines + 1, left := r.left - 1 }
/-- The line `[ls, le)` does not follow the run: the scan ends. -/
@[noinline] def RunScan.setNext (r : RunScan) (ls le : Nat) : RunScan :=
  { r with nextStart := ls, nextEnd := le, hasNext := true }

/-- The round's `step`: the line of the match that ends at `i` joins the run when it is the run's
first or follows it, and the scan goes on while the run may take more; any other line ends the
scan. -/
@[inline] def runStep (buf : ByteArray) (lt : UInt8) (r : RunScan) (i : Nat) : RunScan × Option Nat :=
  let ls := lineStartFrom buf lt r.end i
  if ls == buf.size then (r.setAtEnd, none)
  else
    let le := lineEndAt buf lt ls i
    if r.lines == 0 then
      let more := r.left > 1
      (r.first ls le, if more then some le else none)
    else if ls == r.end then
      let more := r.left > 1
      (r.extend le, if more then some le else none)
    else (r.setNext ls le, none)

/-- What a round leaves of the core. -/
structure RoundOut (Cache S : Type) where
  keep : Bool
  pos : Nat
  cache : Cache
  sink : S
  count : Nat
  lastLineVisited : Nat
  hasSunk : Bool
  hasMatched : Bool
  /-- The core's `lineNumber` and `lastLineCounted`, as the loop's `countLines` leaves them. -/
  lineNumber : Option Nat := none
  lastLineCounted : Nat := 0

/-- The line number at `a`, counted from `(ln, llc)` as `countLines` counts. -/
@[inline] def countTo (buf : ByteArray) (lt : UInt8) (ln : Option Nat) (llc a : Nat) : Option Nat × Nat :=
  match ln with
  | none => (none, llc)
  | some n => if llc ≥ a then (ln, llc) else (some (n + Lines.countRange buf lt llc a), a)

/-- The lines of `[a, e)`, the last one possibly without its terminator. -/
@[inline] def linesIn (buf : ByteArray) (lt : UInt8) (a e : Nat) : Nat :=
  Lines.countRange buf lt a e + (if e > a && buf[e - 1]! != lt then 1 else 0)

/-- The sink's event for the lines `[a, e)` of `buf`, `ln` the number of the first. -/
@[inline] def runMatch (searcher : Searcher) (buf : ByteArray) (abs a e : Nat) (ln : Option Nat := none) : SinkMatch :=
  { lineTerm := searcher.config.lineTerm, absoluteByteOffset := abs + a, lineNumber := ln,
    buffer := buf, bytesRangeInBuffer := ⟨a, e⟩ }

/-- The lines of `buf[pos, e)` to the sink one by one, each numbered as the loop's `countLines` numbers
it: `sinkRun`'s way for a numbered run that starts before the last line counted. The result is the
last answer, the end of the last line handed over, the sink, and the line number and last line
counted it leaves. -/
def runByLine (searcher : Searcher) (buf : ByteArray) (lt : UInt8) (abs e : Nat) :
    Nat → Nat → Option Nat → Nat → S → m (Except SinkError (Bool × Nat × S × Option Nat × Nat))
  | 0, pos, ln, llc, sink => pure (.ok (true, pos, sink, ln, llc))
  | fuel + 1, pos, ln, llc, sink =>
    if pos ≥ e then pure (.ok (true, pos, sink, ln, llc)) else
    let le := match Memchr.memchr lt buf pos e with
      | some i => i + 1
      | none => e
    let (ln, llc) := countTo buf lt ln llc pos
    Sink.matched sink searcher (runMatch searcher buf abs pos le ln) >>= fun
    | .error err => pure (.error err)
    | .ok (false, sink) => pure (.ok (false, le, sink, ln, llc))
    | .ok (true, sink) => runByLine searcher buf lt abs e fuel le ln llc sink

/-- The run `[a, e)` of `k` lines to the sink, numbered as the loop's `countLines` numbers them: as one
event (`Sink.matchedRun`) when the last line counted is at or before its start, its lines then being
numbered one after another from the first's; else line by line (`runByLine`). The result is the
sink's answer, where the run stopped, the sink, and the line number and last line counted it leaves:
the loop's after the run's last line. -/
@[inline] def sinkRun (searcher : Searcher) (sink : S) (buf : ByteArray) (lt : UInt8) (abs a e k : Nat)
    (ln : Option Nat) (llc : Nat) : m (Except SinkError (Bool × Nat × S × Option Nat × Nat)) :=
  if ln.isSome && a < llc then runByLine searcher buf lt abs e (e - a + 1) a ln llc sink
  else
    let (lnA, llcA) := countTo buf lt ln llc a
    Sink.matchedRun sink searcher (runMatch searcher buf abs a e lnA) >>= fun
    | .error err => pure (.error err)
    | .ok (false, stop, sink) => pure (.ok (false, stop, sink, lnA, llcA))
    | .ok (true, stop, sink) =>
      match lnA with
      | none => pure (.ok (true, stop, sink, none, llcA))
      | some n =>
        -- The loop counts up to the start of the run's last line.
        let lastStart := match Memchr.memrchr lt buf a (e - 1) with
          | some j => j + 1
          | none => a
        pure (.ok (true, stop, sink, some (n + (k - 1)), lastStart))

/-- The round without `--invert-match`. One scan from `pos` gathers a run, which goes to the sink
(an empty one too: it is no event); then what ended the scan is acted on: a line that does not
follow the run goes to the sink alone, a candidate line is confirmed by `isMatch`, and the next
scan begins after it. -/
def round (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) (abs : Nat) :
    Nat → Nat → Nat → Cache → S → Nat → Nat → Bool → Bool → Option Nat → Nat →
      m (Except SinkError (RoundOut Cache S))
  | 0, _, _, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                lineNumber := ln, lastLineCounted := llc })
  | _ + 1, 0, _, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                lineNumber := ln, lastLineCounted := llc })
  | fuel + 1, inner + 1, pos, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    if pos ≥ buf.size then
      pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                  lineNumber := ln, lastLineCounted := llc })
    else
    match Matcher.scanCandidateLines matcher buf pos cache
        ({ start := pos, «end» := pos, lines := 0, left := fuel + 1 } : RunScan) (runStep buf lt) with
    | (_, .error e) => pure (.error (toString e))
    | (cache, .ok (r, cand)) =>
      (if r.lines == 0 then
        (fun x => x.map fun (more, stop, sink) => (more, stop, sink, ln, llc)) <$>
          Sink.matchedRun sink searcher (runMatch searcher buf abs r.start r.end ln)
       else sinkRun searcher sink buf lt abs r.start r.end r.lines ln llc) >>= fun
      | .error e => pure (.error e)
      | .ok (false, e, sink, ln, llc) =>
        pure (.ok { keep := false, pos := e, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                    lineNumber := ln, lastLineCounted := llc })
      | .ok (true, _, sink, ln, llc) =>
        -- After the run: the rounds and the searches the two loops have left, and the core's fields.
        let fuel' := if r.lines == 0 then fuel + 1 else min r.left fuel
        let inner' := if r.lines == 0 then inner else buf.size
        let count := count + r.lines
        let llv := if r.lines == 0 then llv else r.end
        let hasSunk := hasSunk || r.lines != 0
        let hasMatched := hasMatched || r.lines != 0
        if r.atEnd then
          pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                      lineNumber := ln, lastLineCounted := llc })
        else if r.hasNext then
          let (ln, llc) := countTo buf lt ln llc r.nextStart
          Sink.matched sink searcher (runMatch searcher buf abs r.nextStart r.nextEnd ln) >>= fun
          | .error e => pure (.error e)
          | .ok (false, sink) =>
            pure (.ok { keep := false, pos := r.nextEnd, cache, sink, count := count + 1, lastLineVisited := llv,
                        hasSunk, hasMatched := true, lineNumber := ln, lastLineCounted := llc })
          | .ok (true, sink) =>
            round searcher matcher buf lt abs (fuel' - 1) (buf.size + 1) r.nextEnd cache sink (count + 1)
              r.nextEnd true true ln llc
        else match cand with
          | none =>
            pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                        lineNumber := ln, lastLineCounted := llc })
          | some i =>
            let ls := lineStartFrom buf lt r.end i
            let le := lineEndAt buf lt ls i
            match Matcher.isMatch matcher (Lines.withoutTerminator (buf.extract ls le) searcher.config.lineTerm)
                cache with
            | (_, .error e) => pure (.error (toString e))
            | (cache, .ok false) =>
              round searcher matcher buf lt abs fuel' inner' le cache sink count llv hasSunk hasMatched ln llc
            | (cache, .ok true) =>
              let (ln, llc) := countTo buf lt ln llc ls
              Sink.matched sink searcher (runMatch searcher buf abs ls le ln) >>= fun
              | .error e => pure (.error e)
              | .ok (false, sink) =>
                pure (.ok { keep := false, pos := le, cache, sink, count := count + 1, lastLineVisited := llv,
                            hasSunk, hasMatched := true, lineNumber := ln, lastLineCounted := llc })
              | .ok (true, sink) =>
                round searcher matcher buf lt abs (fuel' - 1) (buf.size + 1) le cache sink (count + 1) le true true
                  ln llc
termination_by fuel inner => (fuel, inner)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; split <;> omega)
    | (split
       · apply Prod.Lex.right; omega
       · apply Prod.Lex.left; omega)

/-- `findByLineFast` as a recursion on its loop's fuel: the first matching line from `pos`, each
search one scan that stops at its first line (`left := 1`). -/
def firstLine (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) :
    Nat → Nat → Cache → Except String (Option (Nat × Nat) × Cache)
  | 0, _, cache => .ok (none, cache)
  | inner + 1, pos, cache =>
    if pos ≥ buf.size then .ok (none, cache) else
    match Matcher.scanCandidateLines matcher buf pos cache
        ({ start := pos, «end» := pos, lines := 0, left := 1 } : RunScan) (runStep buf lt) with
    | (_, .error e) => .error (toString e)
    | (cache, .ok (r, cand)) =>
      if r.atEnd then .ok (none, cache)
      else if r.lines != 0 then .ok (some (r.start, r.end), cache)
      else match cand with
        | none => .ok (none, cache)
        | some i =>
          let ls := lineStartFrom buf lt pos i
          let le := lineEndAt buf lt ls i
          match Matcher.isMatch matcher (Lines.withoutTerminator (buf.extract ls le) searcher.config.lineTerm)
              cache with
          | (_, .error e) => .error (toString e)
          | (cache, .ok true) => .ok (some (ls, le), cache)
          | (cache, .ok false) => firstLine searcher matcher buf lt inner le cache

/-- The round with `--invert-match`: the next matching line is searched for, and the lines before
it are one run. -/
def roundInvert (searcher : Searcher) (matcher : M) (buf : ByteArray) (lt : UInt8) (abs : Nat) :
    Nat → Nat → Cache → S → Nat → Nat → Bool → Bool → Option Nat → Nat →
      m (Except SinkError (RoundOut Cache S))
  | 0, _, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                lineNumber := ln, lastLineCounted := llc })
  | fuel + 1, pos, cache, sink, count, llv, hasSunk, hasMatched, ln, llc =>
    if pos ≥ buf.size then
      pure (.ok { keep := true, pos := buf.size, cache, sink, count, lastLineVisited := llv, hasSunk, hasMatched,
                  lineNumber := ln, lastLineCounted := llc })
    else
    match firstLine searcher matcher buf lt (buf.size + 1) pos cache with
    | .error e => pure (.error e)
    | .ok (found, cache) =>
      let e := match found with
        | none => buf.size
        | some (ls, _) => ls
      let next := match found with
        | none => buf.size
        | some (_, le) => le
      if e ≤ pos then
        roundInvert searcher matcher buf lt abs fuel next cache sink count llv hasSunk hasMatched ln llc
      else
        let k := linesIn buf lt pos e
        sinkRun searcher sink buf lt abs pos e k ln llc >>= fun
        | .error err => pure (.error err)
        | .ok (false, stopAt, sink, ln, llc) =>
          pure (.ok { keep := false, pos := stopAt, cache, sink, count, lastLineVisited := llv, hasSunk,
                      hasMatched := true, lineNumber := ln, lastLineCounted := llc })
        | .ok (true, _, sink, ln, llc) =>
          roundInvert searcher matcher buf lt abs fuel next cache sink (count + k) e true true ln llc

/-- Which round runs on `buf`, if one does (`some invert`): no context, no `--max-count`, no
`--passthru`, no stop on a line that does not match, no binary detection by the core, a search
that begins at the start of a line, and a sink that takes runs. Not with NUL as
the line terminator either: a byte read beyond the buffer is 0, so a line of a match a matcher put
there would end beyond the buffer, where `Sink.matchedRun` promises nothing. -/
def roundKind (c : Core M Cache S) (buf : ByteArray) : Option Bool :=
  let cfg := c.config
  if cfg.maxContext == 0 && cfg.maxMatches.isNone && !cfg.stopOnNonmatch && !c.binary && !cfg.passthru &&
      c.afterContextLeft == 0 && cfg.lineTerm.asByte != 0 &&
      !Sink.mayQuit (m := m) c.sink c.searcher &&
      (c.pos == 0 || (c.pos ≤ buf.size && buf[c.pos - 1]! == cfg.lineTerm.asByte)) then
    some cfg.invertMatch
  else none

/-- Run a round on the core's parts and put what it leaves back. The core is taken apart with no
`get` before, and the round is called with its arguments, not kept in a closure: either would
share the matcher's cache, whose tables are then copied at the round's first write. -/
@[inline] private def runRound
    (f : Searcher → M → UInt8 → Nat → Nat → Cache → S → Nat → Nat → Bool → Bool → Option Nat → Nat →
      m (Except SinkError (RoundOut Cache S))) : CoreM M Cache S m FastMatchResult :=
  fun c => ExceptT.mk (match c with
    | { searcher, matcher, cache, sink, binary, pos, absoluteByteOffset, binaryByteOffset,
        lineNumber, lastLineCounted, lastLineVisited, afterContextLeft, hasSunk, hasMatched,
        count } =>
      f searcher matcher searcher.config.lineTerm.asByte absoluteByteOffset pos cache sink count
        lastLineVisited hasSunk hasMatched lineNumber lastLineCounted >>= fun
      | .error e => pure (.error e)
      | .ok o => pure (.ok (if o.keep then .«continue» else .stop,
          { searcher, matcher, cache := o.cache, sink := o.sink, binary, pos := o.pos,
            absoluteByteOffset, binaryByteOffset, lineNumber := o.lineNumber, lastLineCounted := o.lastLineCounted,
            lastLineVisited := o.lastLineVisited, afterContextLeft, hasSunk := o.hasSunk,
            hasMatched := o.hasMatched, count := o.count })))

/-- The fast path's loop: one round for each matching line (or, with `--invert-match`, each run of
lines that do not match). `matchByLineFast` runs it where no batched round applies. -/
def matchByLineFastLoop (buf : ByteArray) : CoreM M Cache S m FastMatchResult := do
  for _ in [0:buf.size + 1] do
    let c ← get
    if c.pos ≥ buf.size then break
    if c.config.stopOnNonmatch && c.hasMatched then return .switchToSlow
    -- Read before the matcher call, so that `c` does not hold the core (and its cache) during it.
    let maxContext := c.config.maxContext
    if c.config.invertMatch then
      if !(← matchByLineFastInvert buf) then break
    else
      match ← findByLineFast buf with
      | none => break
      | some line =>
        modify ({ · with hasMatched := true })
        incrementCount
        if maxContext > 0 then
          if !(← afterContextByLine buf line.start) then return .stop
          if !(← beforeContextByLine buf line.start) then return .stop
        setPos line.end
        if !(← sinkMatched buf line) then return .stop
  if !(← afterContextByLine buf buf.size) then return .stop
  let c ← get
  if c.hasExceededMatchLimit && c.afterContextLeft == 0 then return .stop
  setPos buf.size
  return .«continue»

/-- The fast line-by-line search of `buf`: a batched round where one applies (`roundKind`), else
the loop. `roundKind` is read by `modifyGet`, not `get`: a core read by `get` is shared while the
round runs. -/
def matchByLineFast (buf : ByteArray) : CoreM M Cache S m FastMatchResult := do
  match ← modifyGet fun c => (roundKind (m := m) c buf, c) with
  | some false =>
    runRound fun searcher matcher lt abs pos cache sink count llv hasSunk hasMatched ln llc =>
      round searcher matcher buf lt abs (buf.size + 1) (buf.size + 1) pos cache sink count llv hasSunk hasMatched ln llc
  | some true =>
    runRound fun searcher matcher lt abs pos cache sink count llv hasSunk hasMatched ln llc =>
      roundInvert searcher matcher buf lt abs (buf.size + 1) pos cache sink count llv hasSunk hasMatched ln llc
  | none => matchByLineFastLoop buf

/-- Search `buf` from `pos`, line by line; `false` means the search must stop. -/
def matchByLine (buf : ByteArray) : CoreM M Cache S m Bool := do
  -- `modifyGet`, not `get`: a core read by `get` is shared while the fast path runs, and its
  -- cache's tables would be copied at the round's first write (PLAN.md Phase 21, step 2).
  if ← modifyGet fun c => (c.isLineByLineFast, c) then
    match ← matchByLineFast buf with
    | .switchToSlow => matchByLineSlow buf
    | .«continue» => pure true
    | .stop => pure false
  else matchByLineSlow buf

end Core

end Leangrep.Searcher

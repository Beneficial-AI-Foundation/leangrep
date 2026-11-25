import Leangrep.Searcher.Sink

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
private def callSink (f : S → Searcher → m (Except SinkError (α × S))) : CoreM M Cache S m α :=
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
private def callMatcher (f : M → Cache → Cache × Except MErr α) : CoreM M Cache S m α :=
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
private def isMatch (line : ByteArray) : CoreM M Cache S m Bool := do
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
private def countLines (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Unit := modify fun c =>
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
private def binaryStop (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  if (← get).binary then detectBinary buf range else pure false

@[inline]
private def sinkBreakContext (startOfLine : Nat) : CoreM M Cache S m Bool := do
  let c ← get
  let isGap := c.lastLineVisited < startOfLine
  let anyContext := c.config.beforeContext > 0 || c.config.afterContext > 0
  if !anyContext || !c.hasSunk || !isGap then return true
  callSink Sink.contextBreak

@[inline]
private def sinkMatched (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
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

private def findByLineFast (buf : ByteArray) : CoreM M Cache S m (Option Match) := do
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

private def matchByLineFastInvert (buf : ByteArray) : CoreM M Cache S m Bool := do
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

private def matchByLineFast (buf : ByteArray) : CoreM M Cache S m FastMatchResult := do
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

/-- Search `buf` from `pos`, line by line; `false` means the search must stop. -/
def matchByLine (buf : ByteArray) : CoreM M Cache S m Bool := do
  if (← get).isLineByLineFast then
    match ← matchByLineFast buf with
    | .switchToSlow => matchByLineSlow buf
    | .«continue» => pure true
    | .stop => pure false
  else matchByLineSlow buf

end Core

end Leangrep.Searcher

import CODE.Leangrep.Printer.Util
import CODE.Leangrep.Printer.Stats
import CODE.Leangrep.Printer.Counter
import CODE.Leangrep.Printer.Api
import CODE.Leangrep.Bstr.Unicode.Grapheme

/-!
Port of `ripgrep/crates/printer/src/standard.rs`: `Standard`, `StandardSink`, `StandardImpl`
and `PreludeWriter`. The builder is `StandardConfig` (`Printer/Api.lean`) with `build`.

Deliberate differences from Rust:
- Order: Lean needs a definition before its use. `StandardSink`'s methods and its `Sink`
  instance (before `StandardImpl` in Rust) come last, because `matched` and `context` build
  a `StandardImpl` and run its `sink`. Inside `StandardImpl`, the getters and `write_*`
  helpers (last in Rust) come first, then `PreludeWriter` (after `StandardImpl` in Rust),
  then `write_prelude`, `sink_fast`, `sink_slow` and `sink`, which Rust puts first.
  `Standard.needs_match_granularity` comes before `sink`, its caller. The two helpers of
  `sink_slow_multi_line` (`sink_slow_multi_line_only_matching`, `sink_slow_multi_per_match`)
  come before it.
- Colour: Rust's cell `in_color_match` is a local of `write_colored_matches`, handed to
  `start_color_match` and `end_color_match`, which return its new value. It is false whenever
  `write_colored_matches` returns, and no other function reads it (the multi-line paths call
  `write_colored_matches`, never the two directly).
- Rust's `&mut usize` match index, which `write_colored_matches` and `write_exceeded_line`
  advance and the multi-line paths carry from line to line, is a parameter and a result.
- No hyperlinks (SCOPE.md): `write_path_hyperlink` is `write_path`, and the prelude's `start`
  does nothing.
- Time: `begin` and `finish` take the time as an argument, and the `Sink` instance reads it from
  a `MonadClock` (`Printer/Stats.lean`, DECISIONS.md PR-4), where Rust calls `Instant::now()`.
  `finish` reads it before it writes the binary message, so that time is not counted.
- `StandardImpl`'s writes run in `W`, a state over the printer's `CounterWriter` (Rust's
  `RefCell`), with `Except` for the matcher's errors and the stubs. A sink event runs one and
  stores the writer back in the sink's `Standard`. `withWriter` takes the writer out of the
  sink before it builds the `StandardImpl`, so that the output so far is not shared, and so not
  copied, while the event writes (P12.2).
- `StandardImpl`'s field `sink` is `printerSink`: its method `sink` takes the name.
- `u64` offsets and counts are `Nat` (D-021).
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's pool
  serves the printer's searches (`find_iter_at_in_context`, the replacer) as it serves the
  searcher's. Here the sink holds a cache of its own, made by the caller (`sink`, `sinkWithPath`
  take it), in `cache`, and the caller reads it back with the sink after the search. It is an
  `Option` so that a search can take it out of the sink first (`takeCache`, `putCache`): the
  search is then the cache's only owner, and a `Meta.Cache` that another reference holds is
  copied on its first write (P12.3). `none` is only ever seen between the two calls; `takeCache`
  would make a new cache from the matcher then. The searcher's cache is another value (the
  `Sink` class has no way to pass one along).
- `mayQuit` and `matchedRun` (PLAN.md Phase 21, step 4, P21.13 and P21.14; A-75; not Rust's:
  `Searcher/Sink.lean`): `mayQuit` is `false` for a `plainRun` sink, which only goes on, so the
  searcher hands it runs of lines; such a run is written at once (`writeRun`, `runLines`), the
  same bytes and state as `matched` on each line.
- `@[inline]` (P18.2c) on the functions that print a plain line: `StandardImpl`'s getters,
  `write`, `writeLineTerm`, `writeSpec`, `writePath`, `writeLine`, `writeSearchPrelude`, every
  `PreludeWriter` function, `writePrelude`, `sinkFast`, `sink`, `fromMatch`, and
  `StandardSink.withWriter` (with `CounterWriter.write`, `Sunk.fromSinkMatch` and
  `SinkMatch.bytes` in their modules). A function in `W` that is called, not inlined, returns
  the writer in a pair in an `Except`: two objects for each call, about fifteen calls for each
  line. No definition changes.
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match)
open Leangrep.Searcher (SinkMatch SinkContext SinkFinish SinkError LineStep)
open Leangrep.Termcolor (WriteColor ColorSpec)

/-- The standard printer: grep-like output with paths, line numbers and context. -/
structure Standard where
  config : StandardConfig
  wtr : CounterWriter
  «matches» : Array Match := #[]
  deriving Inhabited

/-- `StandardBuilder::build`. -/
def StandardConfig.build (config : StandardConfig) (wtr : Output) : Standard :=
  { config, wtr := CounterWriter.new wtr }

/-- A sink for one search at a time, holding the printer (Rust's `&mut Standard`). -/
structure StandardSink (M Cache : Type) where
  matcher : M
  /-- The cache of the sink's own searches; `none` only while a search has it. -/
  cache : Option Cache
  standard : Standard
  path : Option PrinterPath
  matchCount : Nat := 0
  binaryByteOffset : Option Nat := none
  needsMatchGranularity : Bool
  replacer : Replacer := Replacer.new
  /-- When `begin` ran, in nanoseconds on the clock. -/
  startTime : Nat := 0
  /-- The statistics of the searches on this sink; `some` if the configuration asks for them. -/
  stats : Option Stats := none

namespace Standard

/-- Does printing need the position of every match on a line? -/
def needsMatchGranularity (self : Standard) : Bool :=
  let supportsColor := WriteColor.supportsColor self.wtr
  let matchColored := !self.config.colors.matched.isNone
  -- Colouring requires identifying each individual match.
  (supportsColor && matchColored)
    || self.config.column || self.config.replacement.isSome || self.config.perMatch
    || self.config.onlyMatching || self.config.stats

def newStats (self : Standard) : Option Stats :=
  if self.config.stats then some Stats.new else none

def sink {M Cache : Type} (self : Standard) (matcher : M) (cache : Cache) :
    StandardSink M Cache :=
  { matcher, cache := some cache, standard := self, path := none, stats := self.newStats,
    needsMatchGranularity := self.needsMatchGranularity }

def sinkWithPath {M Cache : Type} (self : Standard) (matcher : M) (cache : Cache) (path : String) :
    StandardSink M Cache :=
  if !self.config.path then self.sink matcher cache
  else
    { matcher, cache := some cache, standard := self,
      path := some ((PrinterPath.new path).withSeparator self.config.separatorPath),
      stats := self.newStats, needsMatchGranularity := self.needsMatchGranularity }

def hasWritten (self : Standard) : Bool := self.wtr.totalCount > 0

/-- The output written so far, leaving it empty; the counts are kept. -/
def takeOutput (self : Standard) : ByteArray × Standard :=
  let (bytes, wtr) := self.wtr.takeOutput
  (bytes, { self with wtr })

end Standard

/-- The writer's state while printing one event. -/
abbrev W := StateT CounterWriter (Except String)

/-- `format!("{:?}", [byte].as_bstr())`: the byte in double quotes, escaped as bstr's `Debug`
does for a one-byte string. -/
def debugByte (b : UInt8) : String :=
  let hex (n : UInt8) : Char := if n < 10 then Char.ofUInt8 (0x30 + n) else Char.ofUInt8 (0x57 + n)
  let body := match b with
    | 0 => "\\0"
    | 9 => "\\t" | 10 => "\\n" | 13 => "\\r"
    | 0x27 => "\\'" | 0x22 => "\\\"" | 0x5C => "\\\\"
    | _ =>
      if 0x20 ≤ b && b ≤ 0x7E then (Char.ofUInt8 b).toString
      else String.ofList ['\\', 'x', hex (b / 16), hex (b % 16)]
  "\"" ++ body ++ "\""

/-- What `StandardImpl` reads: the searcher, the sink, and the event being printed. -/
structure StandardImpl (M Cache : Type) where
  searcher : Searcher
  printerSink : StandardSink M Cache
  sunk : Sunk

namespace StandardImpl

variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache]

def new (searcher : Searcher) (sink : StandardSink M Cache) : StandardImpl M Cache :=
  { searcher, printerSink := sink, sunk := Sunk.empty }

@[inline]
def fromMatch (searcher : Searcher) (sink : StandardSink M Cache) (mat : SinkMatch) :
    StandardImpl M Cache :=
  { searcher, printerSink := sink, sunk := (Sunk.fromSinkMatch mat sink.standard.matches
    sink.replacer.replacement) }

def fromContext (searcher : Searcher) (sink : StandardSink M Cache) (ctx : SinkContext) :
    StandardImpl M Cache :=
  { searcher, printerSink := sink, sunk := (Sunk.fromSinkContext ctx sink.standard.matches
    sink.replacer.replacement) }

@[inline]
def config (self : StandardImpl M Cache) : StandardConfig := self.printerSink.standard.config
@[inline]
def path (self : StandardImpl M Cache) : Option PrinterPath := self.printerSink.path
@[inline]
def isContext (self : StandardImpl M Cache) : Bool := self.sunk.contextKind.isSome

@[inline]
def separatorField (self : StandardImpl M Cache) : ByteArray :=
  if self.isContext then self.config.separatorFieldContext else self.config.separatorFieldMatch

/-- Takes the line's byte length, so a caller measuring a range of a buffer need not extract it
(Rust's `line.len() > max`). -/
@[inline]
def exceedsMaxColumns (self : StandardImpl M Cache) (len : Nat) : Bool :=
  match self.config.maxColumns with
  | some m => len > m
  | none => false

def multiLine (self : StandardImpl M Cache) : Bool :=
  self.searcher.multiLineWithMatcher self.printerSink.matcher

@[inline]
def hasLineTerminator (self : StandardImpl M Cache) (buf : ByteArray) : Bool :=
  self.searcher.lineTerminator.isSuffix buf

@[inline]
def write (buf : ByteArray) : W Unit := modify (·.write buf)

@[inline]
def writeLineTerm (self : StandardImpl M Cache) : W Unit := write self.searcher.lineTerminator.asBytes

@[inline]
def writeSpec (spec : ColorSpec) (buf : ByteArray) : W Unit :=
  modify fun wtr => WriteColor.reset ((WriteColor.setColor wtr spec).write buf)

/-- `write_path`, and `write_path_hyperlink`, which only adds the hyperlink. -/
@[inline]
def writePath (self : StandardImpl M Cache) (path : PrinterPath) : W Unit :=
  writeSpec self.config.colors.path path.asBytes

/-- `trim_ascii_prefix`: `range` without its leading ASCII spaces, if trimming is on. -/
def trimAsciiPrefix (self : StandardImpl M Cache) (slice : ByteArray) (range : Match) : Match :=
  if !self.config.trimAscii then range
  else Printer.trimAsciiPrefix self.searcher.lineTerminator slice range

def highlightOn (self : StandardImpl M Cache) : Bool :=
  !self.config.colors.highlight.isNone && !self.isContext

def startLineHighlight (self : StandardImpl M Cache) : W Unit := do
  if self.highlightOn then modify (WriteColor.setColor · self.config.colors.highlight)

def endLineHighlight (self : StandardImpl M Cache) : W Unit := do
  if self.highlightOn then modify WriteColor.reset

/-- `start_color_match`: `inColorMatch` is Rust's cell, and the result its new value. -/
def startColorMatch (self : StandardImpl M Cache) (inColorMatch : Bool) : W Bool := do
  if inColorMatch then return true
  modify (WriteColor.setColor · self.config.colors.matched)
  return true

/-- `end_color_match`: `inColorMatch` is Rust's cell, and the result its new value. -/
def endColorMatch (self : StandardImpl M Cache) (inColorMatch : Bool) : W Bool := do
  if !inColorMatch then return false
  if self.highlightOn then modify (WriteColor.setColor · self.config.colors.highlight)
  else modify WriteColor.reset
  return false

/-- Write `bytes[line]` with each of `ms` coloured, starting at match `matchIndex`, and
return the index reached (Rust's `&mut usize`). Never writes a line terminator; a match that
goes past `line` is coloured up to its end. -/
def writeColoredMatches (self : StandardImpl M Cache) (bytes : ByteArray) (line : Match)
    (ms : Array Match) (matchIndex : Nat) : W Nat := do
  let mut line := (trimLineTerminator self.searcher bytes line).2
  if ms.isEmpty then
    write (bytes.extract line.start line.end)
    return matchIndex
  self.startLineHighlight
  let mut matchIndex := matchIndex
  let mut inColorMatch := false
  while !line.isEmpty do
    if ms[matchIndex]!.end ≤ line.start then
      if matchIndex + 1 < ms.size then
        matchIndex := matchIndex + 1
        continue
      else
        inColorMatch ← self.endColorMatch inColorMatch
        write (bytes.extract line.start line.end)
        break
    let m := ms[matchIndex]!
    if line.start < m.start then
      let upto := min line.end m.start
      inColorMatch ← self.endColorMatch inColorMatch
      write (bytes.extract line.start upto)
      line := line.withStart upto
    else
      let upto := min line.end m.end
      inColorMatch ← self.startColorMatch inColorMatch
      write (bytes.extract line.start upto)
      line := line.withStart upto
  let _ ← self.endColorMatch inColorMatch
  self.endLineHighlight
  return matchIndex

/-- `write_exceeded_line`; the result is the match index reached (Rust's `&mut usize`), which
only the multi-line paths use. -/
def writeExceededLine (self : StandardImpl M Cache) (bytes : ByteArray) (line : Match)
    (ms : Array Match) (matchIndex : Nat) : W Nat := do
  if self.config.maxColumnsPreview then
    let original := line
    -- `grapheme_indices().map(end).take(max_columns).last().unwrap_or(0)`, stopping early.
    let slice := bytes.extract line.start line.end
    let mut end_ := 0
    for _ in [0:self.config.maxColumns.getD 0] do
      let size := Bstr.Unicode.Grapheme.decodeGrapheme slice end_
      if size == 0 then break
      end_ := end_ + size
    let line := line.withEnd (end_ + line.start)
    let matchIndex ← self.writeColoredMatches bytes line ms matchIndex
    if ms.isEmpty then
      write " [... omitted end of long line]".toUTF8
    else
      let remaining :=
        (ms.filter fun m => m.start ≥ line.end && m.start < original.end).size
      let tense := if remaining == 1 then "match" else "matches"
      write s!" [... {remaining} more {tense}]".toUTF8
    self.writeLineTerm
    return matchIndex
  if self.sunk.originalMatches.isEmpty || self.config.onlyMatching then
    if self.isContext then write "[Omitted long context line]".toUTF8
    else write "[Omitted long matching line]".toUTF8
  else
    write s!"[Omitted long line with {self.sunk.originalMatches.size} matches]".toUTF8
  self.writeLineTerm
  return matchIndex

@[inline]
def writeLine (self : StandardImpl M Cache) (line : ByteArray) : W Unit := do
  let line :=
    if !self.config.trimAscii then line
    else
      let range :=
        Printer.trimAsciiPrefix self.searcher.lineTerminator line (Match.new 0 line.size)
      line.extract range.start range.end
  if self.exceedsMaxColumns line.size then
    let _ ← self.writeExceededLine line (Match.new 0 line.size) self.sunk.matches 0
  else
    write line
    if !self.hasLineTerminator line then self.writeLineTerm

def writeColoredLine (self : StandardImpl M Cache) (ms : Array Match) (bytes : ByteArray) :
    W Unit := do
  -- If we know we aren't going to emit colour, then we can go faster.
  if !WriteColor.supportsColor (← get) || self.config.colors.matched.isNone then
    return ← self.writeLine bytes
  let line := self.trimAsciiPrefix bytes (Match.new 0 bytes.size)
  if self.exceedsMaxColumns bytes.size then
    let _ ← self.writeExceededLine bytes line ms 0
  else
    let _ ← self.writeColoredMatches bytes line ms 0
    self.writeLineTerm

def writePathLine (self : StandardImpl M Cache) : W Unit := do
  if let some path := self.path then
    self.writePath path
    match self.config.pathTerminator with
    | some term => write (ByteArray.mk #[term])
    | none => self.writeLineTerm

@[inline]
def writeSearchPrelude (self : StandardImpl M Cache) : W Unit := do
  let wtr ← get
  if wtr.count > 0 then return
  if let some sep := self.config.separatorSearch then
    if wtr.totalCount > 0 then
      write sep
      self.writeLineTerm
  if self.config.heading then self.writePathLine

def writeBinaryMessage (self : StandardImpl M Cache) (offset : Nat) : W Unit := do
  if !(self.printerSink.matchCount > 0) then return
  let bin := self.searcher.binaryDetection
  if let some byte := bin.quitByte then
    if let some path := self.path then
      self.writePath path
      write ": ".toUTF8
    write (s!"WARNING: stopped searching binary file after match (found {debugByte byte} " ++
      s!"byte around offset {offset})\n").toUTF8
  else if let some byte := bin.convertByte then
    if let some path := self.path then
      self.writePath path
      write ": ".toUTF8
    write s!"binary file matches (found {debugByte byte} byte around offset {offset})\n".toUTF8

def writeContextSeparator (self : StandardImpl M Cache) : W Unit := do
  if let some sep := self.config.separatorContext then
    write sep
    self.writeLineTerm

/-- Which separator the prelude writes before its next field. -/
inductive PreludeSeparator where
  | none
  | fieldSeparator
  | pathTerminator

/-- Writes what comes before a line: path, line number, column, byte offset. -/
structure PreludeWriter (M Cache : Type) where
  std : StandardImpl M Cache
  nextSeparator : PreludeSeparator := .none
  fieldSeparator : ByteArray

namespace PreludeWriter

@[inline]
def new (std : StandardImpl M Cache) : PreludeWriter M Cache := { std, fieldSeparator := std.separatorField }

@[inline]
def config (self : PreludeWriter M Cache) : StandardConfig := self.std.config

@[inline]
def writeSeparator (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := do
  match self.nextSeparator with
  | .none => pure ()
  | .fieldSeparator => write self.fieldSeparator
  | .pathTerminator =>
    if let some term := self.config.pathTerminator then write (ByteArray.mk #[term])
  return { self with nextSeparator := .none }

/-- Without hyperlinks, `start` does nothing and `end` writes the pending separator. -/
@[inline]
def «end» (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := self.writeSeparator

@[inline]
def writePath (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := do
  -- With headings, the path is printed above the lines, not before each.
  if self.config.heading then return self
  let some path := self.std.path | return self
  let self ← self.writeSeparator
  self.std.writePath path
  return { self with
    nextSeparator := if self.config.pathTerminator.isSome then .pathTerminator
      else .fieldSeparator }

@[inline]
def writeLineNumber (self : PreludeWriter M Cache) (line : Option Nat) : W (PreludeWriter M Cache) := do
  let some lineNumber := line | return self
  let self ← self.writeSeparator
  writeSpec self.config.colors.line (DecimalFormatter.new lineNumber)
  return { self with nextSeparator := .fieldSeparator }

@[inline]
def writeColumnNumber (self : PreludeWriter M Cache) (column : Option Nat) : W (PreludeWriter M Cache) := do
  if !self.config.column then return self
  let some columnNumber := column | return self
  let self ← self.writeSeparator
  writeSpec self.config.colors.column (DecimalFormatter.new columnNumber)
  return { self with nextSeparator := .fieldSeparator }

@[inline]
def writeByteOffset (self : PreludeWriter M Cache) (offset : Nat) : W (PreludeWriter M Cache) := do
  if !self.config.byteOffset then return self
  let self ← self.writeSeparator
  writeSpec self.config.colors.column (DecimalFormatter.new offset)
  return { self with nextSeparator := .fieldSeparator }

end PreludeWriter

@[inline]
def writePrelude (self : StandardImpl M Cache) (absoluteByteOffset : Nat) (lineNumber : Option Nat)
    (column : Option Nat) : W Unit := do
  let prelude := PreludeWriter.new self
  let prelude ← prelude.writePath
  let prelude ← prelude.writeLineNumber lineNumber
  let prelude ← prelude.writeColumnNumber column
  let prelude ← prelude.writeByteOffset absoluteByteOffset
  let _ ← prelude.end

@[inline]
def sinkFast (self : StandardImpl M Cache) : W Unit := do
  self.writePrelude self.sunk.absoluteByteOffset self.sunk.lineNumber none
  self.writeLine self.sunk.bytes

def sinkFastMultiLine (self : StandardImpl M Cache) : W Unit := do
  let lines := (self.sunk.lines self.searcher.lineTerminator.asByte).toArray
  let mut absoluteByteOffset := self.sunk.absoluteByteOffset
  for (line, i) in lines.zipIdx do
    self.writePrelude absoluteByteOffset (self.sunk.lineNumber.map (· + i)) none
    absoluteByteOffset := absoluteByteOffset + line.size
    self.writeLine line

def sinkSlow (self : StandardImpl M Cache) : W Unit := do
  let ms := self.sunk.matches
  if self.config.onlyMatching then
    for m in ms do
      self.writePrelude (self.sunk.absoluteByteOffset + m.start) self.sunk.lineNumber
        (some (m.start + 1))
      let buf := self.sunk.bytes.extract m.start m.end
      self.writeColoredLine #[Match.new 0 buf.size] buf
  else if self.config.perMatch then
    for m in ms do
      self.writePrelude (self.sunk.absoluteByteOffset + m.start) self.sunk.lineNumber
        (some (m.start + 1))
      self.writeColoredLine #[m] self.sunk.bytes
  else
    self.writePrelude self.sunk.absoluteByteOffset self.sunk.lineNumber
      (ms[0]?.map (·.start + 1))
    self.writeColoredLine ms self.sunk.bytes

def sinkSlowMultiLineOnlyMatching (self : StandardImpl M Cache) : W Unit := do
  let spec := self.config.colors.matched
  let bytes := self.sunk.bytes
  let ms := self.sunk.matches
  let mut midx := 0
  let mut count := 0
  for line0 in (LineStep.new self.searcher.lineTerminator.asByte 0 bytes.size).matches bytes do
    let mut line := self.trimAsciiPrefix bytes (trimLineTerminator self.searcher bytes line0).2
    while !line.isEmpty do
      if ms[midx]!.end ≤ line.start then
        if midx + 1 < ms.size then
          midx := midx + 1
          continue
        else
          break
      let m := ms[midx]!
      if line.start < m.start then
        line := line.withStart (min line.end m.start)
      else
        let upto := min line.end m.end
        self.writePrelude (self.sunk.absoluteByteOffset + m.start)
          (self.sunk.lineNumber.map (· + count)) (some (m.start + 1))
        let thisLine := line.withEnd upto
        line := line.withStart upto
        if self.exceedsMaxColumns (thisLine.end - thisLine.start) then
          midx ← self.writeExceededLine bytes thisLine ms midx
        else
          writeSpec spec (bytes.extract thisLine.start thisLine.end)
          self.writeLineTerm
    count := count + 1

def sinkSlowMultiPerMatch (self : StandardImpl M Cache) : W Unit := do
  let spec := self.config.colors.matched
  let bytes := self.sunk.bytes
  for m in self.sunk.matches do
    let mut count := 0
    for line0 in (LineStep.new self.searcher.lineTerminator.asByte 0 bytes.size).matches bytes do
      if line0.start ≥ m.end then
        break
      else if line0.end ≤ m.start then
        count := count + 1
        continue
      -- `m.start - line0.start` saturates, as `saturating_sub` does.
      self.writePrelude (self.sunk.absoluteByteOffset + line0.start)
        (self.sunk.lineNumber.map (· + count)) (some (m.start - line0.start + 1))
      count := count + 1
      let mut line := self.trimAsciiPrefix bytes (trimLineTerminator self.searcher bytes line0).2
      if self.exceedsMaxColumns (line.end - line.start) then
        let _ ← self.writeExceededLine bytes line #[m] 0
        continue
      while !line.isEmpty do
        if m.end ≤ line.start then
          write (bytes.extract line.start line.end)
          line := line.withStart line.end
        else if line.start < m.start then
          let upto := min line.end m.start
          write (bytes.extract line.start upto)
          line := line.withStart upto
        else
          let upto := min line.end m.end
          writeSpec spec (bytes.extract line.start upto)
          line := line.withStart upto
      self.writeLineTerm
      -- vimgrep wants one line per match, even for a match over several lines (rg #1866).
      if self.config.perMatchOneLine then break

def sinkSlowMultiLine (self : StandardImpl M Cache) : W Unit := do
  if self.config.onlyMatching then return ← self.sinkSlowMultiLineOnlyMatching
  if self.config.perMatch then return ← self.sinkSlowMultiPerMatch
  let bytes := self.sunk.bytes
  let ms := self.sunk.matches
  let mut midx := 0
  let mut count := 0
  for line0 in (LineStep.new self.searcher.lineTerminator.asByte 0 bytes.size).matches bytes do
    self.writePrelude (self.sunk.absoluteByteOffset + line0.start)
      (self.sunk.lineNumber.map (· + count)) (some (ms[0]!.start + 1))
    count := count + 1
    let line := self.trimAsciiPrefix bytes line0
    if self.exceedsMaxColumns (line.end - line.start) then
      midx ← self.writeExceededLine bytes line ms midx
    else
      midx ← self.writeColoredMatches bytes line ms midx
      self.writeLineTerm

@[inline]
def sink (self : StandardImpl M Cache) : W Unit := do
  self.writeSearchPrelude
  let multi := self.multiLine && !self.isContext
  if self.sunk.matches.isEmpty then
    if multi then self.sinkFastMultiLine else self.sinkFast
  else
    if multi then self.sinkSlowMultiLine else self.sinkSlow

end StandardImpl

namespace StandardSink

variable {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [Matcher.Captures Caps] [ToString MErr]

def hasMatch (self : StandardSink M Cache) : Bool := self.matchCount > 0

/-- Run `f` on the printer's writer, keeping what it wrote. `f` gets the sink with the writer
taken out, so the writer is not shared while `f` writes (it would copy all of the file's output
so far otherwise; P12.2). -/
@[inline]
def withWriter (self : StandardSink M Cache) (f : StandardSink M Cache → W Unit) :
    Except SinkError (StandardSink M Cache) := do
  let wtr := self.standard.wtr
  let self := { self with standard := { self.standard with wtr := default } }
  let ((), wtr) ← (f self).run wtr
  return { self with standard := { self.standard with wtr } }

/-- The sink's cache, taken out of the sink, which keeps `none` until `putCache`: the search
that follows is the cache's only owner. A sink that has none (it never does between searches)
gets a new one. -/
def takeCache (self : StandardSink M Cache) : Cache × StandardSink M Cache :=
  (self.cache.getD (Matcher.newCache self.matcher), { self with cache := none })

def putCache (self : StandardSink M Cache) (cache : Cache) : StandardSink M Cache :=
  { self with cache := some cache }

/-- Store in the printer the matches in `bytes[range]`, relative to the range's start, if
printing needs them. -/
def recordMatches (self : StandardSink M Cache) (searcher : Searcher) (bytes : ByteArray)
    (range : Match) : Except SinkError (StandardSink M Cache) := do
  let setMatches (self : StandardSink M Cache) (ms : Array Match) : StandardSink M Cache :=
    { self with standard := { self.standard with «matches» := ms } }
  if !self.needsMatchGranularity then return setMatches self #[]
  let (cache, self) := self.takeCache
  let ((cache, r), ms) := foldMatchesInContext searcher self.matcher cache bytes range #[] fun ms m =>
    (ms.push (Match.new (m.start - range.start) (m.end - range.start)), true)
  r
  let self := self.putCache cache
  -- Don't report empty matches appearing at the end of the bytes.
  let ms := match ms.back? with
    | some last => if last.isEmpty && last.start >= range.end then ms.pop else ms
    | none => ms
  return setMatches self ms

/-- Replace the matches in `bytes[range]`, if the configuration asks for it; the result is
read with `replacer.replacement`. -/
def replace (self : StandardSink M Cache) (searcher : Searcher) (bytes : ByteArray)
    (range : Match) : Except SinkError (StandardSink M Cache) := do
  let self := { self with replacer := self.replacer.clear }
  match self.standard.config.replacement with
  | none => return self
  | some replacement =>
    let (cache, self) := self.takeCache
    let (cache, r) := self.replacer.replaceAll searcher self.matcher cache bytes range replacement
    let self := self.putCache cache
    return { self with replacer := ← r }

def matched (self : StandardSink M Cache) (searcher : Searcher) (mat : SinkMatch) :
    Except SinkError (Bool × StandardSink M Cache) := do
  let self := { self with matchCount := self.matchCount + 1 }
  let self ← self.recordMatches searcher mat.buffer mat.bytesRangeInBuffer
  let self ← self.replace searcher mat.buffer mat.bytesRangeInBuffer
  let self := match self.stats with
    | some st =>
      let st := (st.addMatches self.standard.«matches».size).addMatchedLines mat.lines.count
      { self with stats := some st }
    | none => self
  if searcher.binaryDetection.convertByte.isSome && self.binaryByteOffset.isSome then
    return (false, self)
  let self ← self.withWriter fun s => (StandardImpl.fromMatch searcher s mat).sink
  return (true, self)

def context (self : StandardSink M Cache) (searcher : Searcher) (ctx : SinkContext) :
    Except SinkError (Bool × StandardSink M Cache) := do
  let self := { self with standard := { self.standard with «matches» := #[] },
                          replacer := self.replacer.clear }
  let self ← if searcher.invertMatch then do
      let self ← self.recordMatches searcher ctx.bytes (Match.new 0 ctx.bytes.size)
      self.replace searcher ctx.bytes (Match.new 0 ctx.bytes.size)
    else pure self
  if searcher.binaryDetection.convertByte.isSome && self.binaryByteOffset.isSome then
    return (false, self)
  let self ← self.withWriter fun s => (StandardImpl.fromContext searcher s ctx).sink
  return (true, self)

def contextBreak (self : StandardSink M Cache) (searcher : Searcher) :
    Except SinkError (Bool × StandardSink M Cache) := do
  return (true, ← self.withWriter fun s => (StandardImpl.new searcher s).writeContextSeparator)

def binaryData (self : StandardSink M Cache) (_searcher : Searcher) (binaryByteOffset : Nat) :
    Except SinkError (Bool × StandardSink M Cache) :=
  .ok (true, { self with binaryByteOffset := some binaryByteOffset })

/-- `begin`, at time `now` of the clock. -/
def begin (self : StandardSink M Cache) (_searcher : Searcher) (now : Nat) :
    Except SinkError (Bool × StandardSink M Cache) :=
  .ok (true, { self with
    standard := { self.standard with wtr := self.standard.wtr.resetCount },
    startTime := now, matchCount := 0, binaryByteOffset := none })

/-- `finish`, at time `now` of the clock. -/
def finish (self : StandardSink M Cache) (searcher : Searcher) (finish : SinkFinish) (now : Nat) :
    Except SinkError (StandardSink M Cache) := do
  let self ← match self.binaryByteOffset with
    | some offset =>
      self.withWriter fun s => (StandardImpl.new searcher s).writeBinaryMessage offset
    | none => pure self
  match self.stats with
  | none => return self
  | some st =>
    let st := st.addElapsed (now - self.startTime) |>.addSearches 1
    let st := if self.matchCount > 0 then st.addSearchesWithMatch 1 else st
    let st := (st.addBytesSearched finish.byteCount).addBytesPrinted self.standard.wtr.count
    return { self with stats := some st }

/-- Whether `matched` prints a line with no matcher call and only goes on (PLAN.md Phase 21, step
4, P21.13, A-75): no match positions needed (no colour, `--column`, `-o`, statistics), no
replacement, no trimming, no `--max-columns`, no byte offset, not multi-line, and no binary data
found under `convert` (where `matched` answers `false`). Only such a sink takes runs (`mayQuit`). -/
def plainRun (self : StandardSink M Cache) (searcher : Searcher) : Bool :=
  !self.needsMatchGranularity && self.standard.config.replacement.isNone && self.stats.isNone &&
  !(searcher.binaryDetection.convertByte.isSome && self.binaryByteOffset.isSome) &&
  !self.standard.config.trimAscii && self.standard.config.maxColumns.isNone &&
  !self.standard.config.byteOffset && !WriteColor.supportsColor self.standard.wtr &&
  !searcher.multiLineWithMatcher self.matcher

/-- `n` in decimal, appended to `out` (`DecimalFormatter.new n`'s bytes, without the string). -/
def pushDec (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then out.push (48 + n.toUInt8) else (pushDec out (n / 10)).push (48 + (n % 10).toUInt8)
termination_by n
decreasing_by omega

/-- The lines of `buf[pos, e)` appended to `out` as a plain sink prints each: `pre` (the path and
its separator, or nothing), the line number `ln` and `sep` if there is one, the line, and the
terminator `term` if the line has none; with how many lines, added to `k`. -/
def runLines (buf : ByteArray) (lt : UInt8) (term pre sep : ByteArray) (e : Nat) :
    Nat → Nat → Option Nat → Nat → ByteArray → Nat × ByteArray
  | 0, _, _, k, out => (k, out)
  | fuel + 1, pos, ln, k, out =>
    if pos ≥ e then (k, out) else
    let le := match Memchr.memchr lt buf pos e with
      | some i => i + 1
      | none => e
    let out := out ++ pre
    let out := match ln with
      | some n => pushDec out n ++ sep
      | none => out
    let out := buf.copySlice pos out out.size (le - pos)
    let out := if buf[le - 1]! == lt then out else out ++ term
    runLines buf lt term pre sep e fuel le (ln.map (· + 1)) (k + 1) out

/-- The run `mat` printed as `matched` prints each of its lines, for a `plainRun` sink (PLAN.md
Phase 21, step 4, P21.14): the search's prelude if nothing is written yet, then each line with its
prelude, appended to the printer's output in place. With no path before a line and no line numbers
the run is copied at once. -/
def writeRun (self : StandardSink M Cache) (searcher : Searcher) (mat : SinkMatch) :
    Except SinkError (StandardSink M Cache) := do
  let self ← if self.standard.wtr.count == 0 then
      self.withWriter fun s => (StandardImpl.new searcher s).writeSearchPrelude
    else pure self
  let cfg := self.standard.config
  let lt := searcher.lineTerminator
  let pre := match self.path with
    | some p => if cfg.heading then ByteArray.empty else
        p.asBytes ++ (match cfg.pathTerminator with
          | some t => ByteArray.empty.push t
          | none => cfg.separatorFieldMatch)
    | none => ByteArray.empty
  -- The writer is taken out of the sink, so that its bytes are not shared while they grow.
  let wtr := self.standard.wtr
  let self := { self with standard := { self.standard with wtr := default } }
  let bytes0 := wtr.wtr.bytes
  let size0 := bytes0.size
  let wtr := { wtr with wtr := { wtr.wtr with bytes := .empty } }
  let r := mat.bytesRangeInBuffer
  let (k, bytes) := if pre.isEmpty && mat.lineNumber.isNone then
      let lb := lt.asByte
      let open_ := r.end > r.start && mat.buffer[r.end - 1]! != lb
      let k := Searcher.Lines.countRange mat.buffer lb r.start r.end + (if open_ then 1 else 0)
      let out := mat.buffer.copySlice r.start bytes0 size0 (r.end - r.start)
      (k, if open_ then out ++ lt.asBytes else out)
    else
      runLines mat.buffer lt.asByte lt.asBytes pre cfg.separatorFieldMatch r.end (r.len + 1) r.start
        mat.lineNumber 0 bytes0
  let wtr := { wtr with wtr := { wtr.wtr with bytes }, count := wtr.count + (bytes.size - size0) }
  return { self with standard := { self.standard with wtr, «matches» := #[] },
                     matchCount := self.matchCount + k, replacer := self.replacer.clear }

instance {m : Type → Type} [Monad m] [MonadClock m] : Searcher.Sink (StandardSink M Cache) m where
  matched s searcher mat := pure (s.matched searcher mat)
  context s searcher ctx := pure (s.context searcher ctx)
  contextBreak s searcher := pure (s.contextBreak searcher)
  binaryData s searcher off := pure (s.binaryData searcher off)
  begin s searcher := do pure (s.begin searcher (← MonadClock.monoNanosNow))
  finish s searcher fin := do pure (s.finish searcher fin (← MonadClock.monoNanosNow))
  -- A run of a plain sink is written at once (PLAN.md Phase 21, step 4, P21.14); any other run is
  -- the lines one by one, as the default does. `LeangrepProofs/Printer/Standard.lean` proves the two
  -- equal.
  matchedRun s searcher mat :=
    -- `writeRun` splits the run at the searcher's terminator, the default at the event's: the two are
    -- the same for every event the searcher makes, and the default runs otherwise.
    if s.plainRun searcher && decide (mat.lineTerm = searcher.lineTerminator) then
      -- An empty run is no event: the default leaves the sink as it is.
      if mat.bytesRangeInBuffer.end ≤ mat.bytesRangeInBuffer.start then
        pure (.ok (true, mat.bytesRangeInBuffer.start, s))
      else pure ((fun s => (true, mat.bytesRangeInBuffer.end, s)) <$> s.writeRun searcher mat)
    else
      Searcher.Sink.matchedRunLines (fun s se mat => pure (s.matched se mat)) searcher mat
        (mat.bytesRangeInBuffer.len + 1) mat.bytesRangeInBuffer.start mat.lineNumber s
  -- A plain sink only goes on, so the searcher may hand it runs (PLAN.md Phase 21, step 4, P21.13).
  mayQuit s searcher := !s.plainRun searcher

end StandardSink

end Leangrep.Printer

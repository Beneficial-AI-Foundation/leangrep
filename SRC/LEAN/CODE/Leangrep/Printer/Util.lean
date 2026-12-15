import CODE.Leangrep.Searcher
import CODE.Leangrep.Os

/-!
Port of `ripgrep/crates/printer/src/util.rs`: `Replacer`, `Sunk`, `PrinterPath`,
`NiceDuration`, `DecimalFormatter`, `trim_ascii_prefix`, `find_iter_at_in_context`,
`trim_line_terminator`, `replace_with_captures_in_context`.

Deliberate differences from Rust:
- Order: `Replacer` comes after `trim_line_terminator` and
  `replace_with_captures_in_context`, which it calls (first in Rust).
- `Replacer` holds `dst` and `matches` directly, not an `Option<Space>`: the captures value
  is asked of the matcher on each `replace_all` (Rust allocates it once, lazily), so its error
  surfaces at the same call. `fmt::Debug` is not ported.
- `NiceDuration` holds nanoseconds in a `Nat`, not a `Duration`. It has no `Serialize` impl
  until the JSON printer (P11.8b). `PrinterPath`'s hyperlink is skipped (SCOPE.md).
- `MAX_LOOK_AHEAD` is from `lib.rs`; it lives here, its only user, until `Printer.lean` (P6.4).
- `Sunk` holds copies of its bytes and matches (Lean has no borrowed slices).
- `PrinterPath` holds the path's bytes, `Os.encode` of the OS string that is the path (D-008,
  A-18: Rust's `as_bytes`), so a name that is not UTF-8 is printed as the bytes it has.
- `DecimalFormatter` is `toString`: Rust hand-rolls it only to skip its formatting machinery.
- `findIterAtInContext` runs its callback in any monad, and returns the matcher's error as its
  message (Rust's `io::Error::error_message`). `trimLineTerminator` returns the trimmed range
  with the removed terminator (Rust's `&mut Match`).
- The matcher's cache (P17.6b, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's pool
  serves the printer's searches too. Here `findIterAtInContext`, `replaceWithCapturesInContext`
  and `Replacer.replaceAll` take the cache after the matcher and return it with their result,
  on a matcher error too; a sink keeps its own (`Printer/Standard.lean`).
- `trimLineTerminator` tests the terminator with `isSuffixRange` (P18.2d), which reads the last
  byte of the range in the buffer; Rust's `lineterm.is_suffix(&buf[*line])` reads it through a
  slice, and the port's first form copied the range to do so. `LeangrepProofs/Printer/Util.lean`
  proves the two tests equal (`isSuffixRange_eq`).
- `foldIterAtInContext` and its loop `foldIterGo` (PLAN.md Phase 21, step 3, P21.11; not Rust's): the
  printing and summary sinks call `findIterAtInContext` with a callback that only updates a state, so they
  call this pure fold instead, which builds none of `StateM`'s closures a match.
  `LeangrepProofs/Printer/Util.lean` proves it equal to `findIterAtInContext` run in `StateM`.
- `foldMatchesInContext` (PLAN.md Phase 21, step 3, P21.12; not Rust's): `foldIterAtInContext` through
  the matcher's `foldMatchesTo`, which a matcher may answer without the copy of the buffer; the sinks
  call it. `LeangrepProofs/Printer/Util.lean` proves it equal to `foldIterAtInContext` for a matcher
  whose `foldMatchesTo` is the default body (`foldMatchesInContext_eq`).
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match LineTerminator)
open Leangrep.Searcher (SinkMatch SinkContext SinkContextKind LineIter)

/-- How far past a match a multi-line search may look to find the match again. -/
def MAX_LOOK_AHEAD : Nat := 128

/-- A match or a context line, with the individual matches on it, possibly after a
replacement (`bytes` and `matches` are then the replacement's, `originalMatches` the
searcher's). -/
structure Sunk where
  bytes : ByteArray
  absoluteByteOffset : Nat
  lineNumber : Option Nat
  contextKind : Option SinkContextKind
  «matches» : Array Match
  originalMatches : Array Match
  deriving Inhabited

namespace Sunk

def empty : Sunk :=
  { bytes := .empty, absoluteByteOffset := 0, lineNumber := none, contextKind := none,
    «matches» := #[], originalMatches := #[] }

@[inline]
def fromSinkMatch (sunk : SinkMatch) (originalMatches : Array Match)
    (replacement : Option (ByteArray × Array Match)) : Sunk :=
  let (bytes, «matches») := replacement.getD (sunk.bytes, originalMatches)
  { bytes, absoluteByteOffset := sunk.absoluteByteOffset, lineNumber := sunk.lineNumber,
    contextKind := none, «matches», originalMatches }

def fromSinkContext (sunk : SinkContext) (originalMatches : Array Match)
    (replacement : Option (ByteArray × Array Match)) : Sunk :=
  let (bytes, «matches») := replacement.getD (sunk.bytes, originalMatches)
  { bytes, absoluteByteOffset := sunk.absoluteByteOffset, lineNumber := sunk.lineNumber,
    contextKind := some sunk.kind, «matches», originalMatches }

def lines (self : Sunk) (lineTerm : UInt8) : LineIter := LineIter.new lineTerm self.bytes

end Sunk

/-- A path ready for printing: its bytes, with the separator replaced if asked. -/
structure PrinterPath where
  bytes : ByteArray
  deriving BEq, Inhabited

namespace PrinterPath

/-- The path's bytes; on Windows a lone surrogate is printed as U+FFFD, as rg does. -/
def new (path : String) : PrinterPath := { bytes := Os.encode (Os.lossyOnWindows path) }

/-- Replace every `/` with `sep`, if given, and on Windows every `\` too (Rust's
`cfg!(windows) && *b == b'\\'`); elsewhere `\` is not a separator. -/
def withSeparator (self : PrinterPath) (sep : Option UInt8) : PrinterPath :=
  match sep with
  | none => self
  | some sep => { bytes := ⟨self.bytes.data.map fun b =>
      if b == '/'.toUInt8 || (System.Platform.isWindows && b == '\\'.toUInt8) then sep else b⟩ }

def asBytes (self : PrinterPath) : ByteArray := self.bytes

end PrinterPath

/-- `NiceDuration`: a duration in nanoseconds, with a nicer `Display`. -/
structure NiceDuration where
  nanos : Nat := 0
  deriving BEq, Inhabited, Repr

namespace NiceDuration

-- ponytail: rounds to the nearest microsecond from integers, half up. Rust formats the `f64`
-- `secs + nanos / 1e9` with `{:0.6}`, which can round the other way when the seventh decimal
-- is a 5. The difftests normalise every time (D-025). Upgrade path: an exact `f64` model.
/-- `{:0.6}` of the duration's seconds, `as_secs_f64`: `S.UUUUUU`, without the `s`. -/
def fractionalSeconds (self : NiceDuration) : String :=
  let micros := (self.nanos + 500) / 1000
  let frac := toString (micros % 1000000)
  s!"{micros / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}"

/-- `Display`: `{:0.6}s`. -/
instance : ToString NiceDuration := ⟨fun d => d.fractionalSeconds ++ "s"⟩

end NiceDuration

/-- `DecimalFormatter::new(n).as_bytes()`: `n` in decimal ASCII. -/
def DecimalFormatter.new (n : Nat) : ByteArray := (toString n).toUTF8

/-- Move `range`'s start past its leading ASCII whitespace, stopping at a line terminator
byte. -/
def trimAsciiPrefix (lineTerm : LineTerminator) (slice : ByteArray) (range : Match) : Match :=
  let isSpace (b : UInt8) : Bool :=
    b == 9 || b == 10 || b == 11 || b == 12 || b == 13 || b == 32
  let term := lineTerm.asBytes
  let rec count (i : Nat) : Nat :=
    if h : i < range.end ∧ i < slice.size then
      let b := slice[i]
      if isSpace b && !term.data.contains b then count (i + 1) else i
    else i
  termination_by range.end - i
  range.withStart (count range.start)

/-- `lineTerm.isSuffix (buf.extract start «end»)` without the copy: does `buf[start..end]`, its end
clamped to the buffer as `extract` clamps it, end with the terminator's last byte? Equal to that
expression (`LeangrepProofs/Printer/Util.lean`, `isSuffixRange_eq`). `findIterAtInContext` and
`Replacer.replaceAll` ask it of `buf[0..end]`, the whole buffer up to the line's end, for every
line whose matches are looked at: that copy cost 9 to 18% of such searches (PLAN.md P18.2d). -/
def isSuffixRange (lineTerm : LineTerminator) (buf : ByteArray) (start «end» : Nat) : Bool :=
  let stop := min «end» buf.size
  start < stop && buf[stop - 1]! == lineTerm.asByte

/-- If `buf[line]` ends with the searcher's line terminator, the range without it (and without
a `\r` before it for CRLF), and the removed bytes; otherwise `line` and no bytes. -/
def trimLineTerminator (searcher : Searcher) (buf : ByteArray) (line : Match) :
    ByteArray × Match :=
  let lineterm := searcher.lineTerminator
  if isSuffixRange lineterm buf line.start line.end then
    let e := line.end - 1
    let e := if lineterm.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8 then e - 1 else e
    (buf.extract e line.end, line.withEnd e)
  else (.empty, line)

/-- Call `matched` on each match in `bytes` that starts in `range`, as the searcher found
them: a single-line search sees the line without its terminator, so look-around cannot see
it; a multi-line search sees at most `MAX_LOOK_AHEAD` bytes past the range. -/
def findIterAtInContext {M Caps Err Cache : Type} [Matcher M Caps Err Cache] [ToString Err]
    {m : Type → Type} [Monad m] (searcher : Searcher) (matcher : M) (cache : Cache)
    (bytes : ByteArray) (range : Match) (matched : Match → m Bool) :
    m (Cache × Except String Unit) := do
  let bytes :=
    if searcher.multiLineWithMatcher matcher then
      if bytes.size - range.end >= MAX_LOOK_AHEAD then bytes.extract 0 (range.end + MAX_LOOK_AHEAD)
      else bytes
    else
      let (_, m) := trimLineTerminator searcher bytes (Match.new 0 range.end)
      bytes.extract 0 m.end
  let (cache, r) ← Matcher.findIterAt matcher bytes range.start cache fun m =>
    if m.start >= range.end then pure false else matched m
  return (cache, r.mapError toString)

/-- The loop of `foldIterAtInContext` (PLAN.md Phase 21, step 3): `Matcher.tryFindIterAt`'s, written as a
recursion whose state is its arguments, with the callback a pure `step` that answers the new state and
whether to go on. `fuel` bounds the rounds, as `tryFindIterAt`'s range does (`size + 2`). The state
comes back on every exit, as `StateM`'s does. -/
@[specialize] def foldIterGo {M Caps Err Cache σ : Type} [Matcher M Caps Err Cache] (matcher : M)
    (hay : ByteArray) (step : σ → Match → σ × Bool) :
    Nat → Nat → Option Nat → Cache → σ → (Cache × Except Err Unit) × σ
  | 0, _, _, cache, s => ((cache, .ok ()), s)
  | fuel + 1, lastEnd, lastMatch, cache, s =>
    if lastEnd > hay.size then ((cache, .ok ()), s) else
    match Matcher.findAt matcher hay lastEnd cache with
    | (cache, .error e) => ((cache, .error e), s)
    | (cache, .ok none) => ((cache, .ok ()), s)
    | (cache, .ok (some m)) =>
      if m.start == m.end then
        if lastMatch == some m.end then foldIterGo matcher hay step fuel (m.end + 1) lastMatch cache s
        else match step s m with
          | (s, true) => foldIterGo matcher hay step fuel (m.end + 1) (some m.end) cache s
          | (s, false) => ((cache, .ok ()), s)
      else match step s m with
        | (s, true) => foldIterGo matcher hay step fuel m.end (some m.end) cache s
        | (s, false) => ((cache, .ok ()), s)

/-- `findIterAtInContext` run in `StateM σ`, for a callback that is a pure `step` (PLAN.md Phase 21,
step 3; not Rust's): the same cut of `bytes`, the same searches, without the monad's closures.
`LeangrepProofs/Printer/Util.lean` proves it equal to `findIterAtInContext` in `StateM σ`
(`foldIterAtInContext_eq`). -/
@[inline] def foldIterAtInContext {M Caps Err Cache σ : Type} [Matcher M Caps Err Cache] [ToString Err]
    (searcher : Searcher) (matcher : M) (cache : Cache) (bytes : ByteArray) (range : Match) (s : σ)
    (step : σ → Match → σ × Bool) : (Cache × Except String Unit) × σ :=
  let bytes :=
    if searcher.multiLineWithMatcher matcher then
      if bytes.size - range.end >= MAX_LOOK_AHEAD then bytes.extract 0 (range.end + MAX_LOOK_AHEAD)
      else bytes
    else
      let (_, m) := trimLineTerminator searcher bytes (Match.new 0 range.end)
      bytes.extract 0 m.end
  let ((cache, r), s) := foldIterGo matcher bytes
    (fun s m => if m.start >= range.end then (s, false) else step s m) (bytes.size + 2) range.start none
    cache s
  ((cache, r.mapError toString), s)

/-- Where `findIterAtInContext` cuts `bytes` for `range`: the line's end without its terminator for a
single-line search, `MAX_LOOK_AHEAD` bytes past the range (or the buffer's end) for a multi-line one. -/
@[inline] def contextEnd {M Caps Err Cache : Type} [Matcher M Caps Err Cache] (searcher : Searcher)
    (matcher : M) (bytes : ByteArray) (range : Match) : Nat :=
  if searcher.multiLineWithMatcher matcher then
    if bytes.size - range.end >= MAX_LOOK_AHEAD then range.end + MAX_LOOK_AHEAD
    else bytes.size
  else (trimLineTerminator searcher bytes (Match.new 0 range.end)).2.end

/-- `foldIterAtInContext` through `Matcher.foldMatchesTo` (PLAN.md Phase 21, step 3, P21.12; not Rust's):
the matches of `bytes` cut at `contextEnd`, which the matcher may find without copying it. -/
@[inline] def foldMatchesInContext {M Caps Err Cache σ : Type} [Matcher M Caps Err Cache] [ToString Err]
    (searcher : Searcher) (matcher : M) (cache : Cache) (bytes : ByteArray) (range : Match) (s : σ)
    (step : σ → Match → σ × Bool) : (Cache × Except String Unit) × σ :=
  let ((cache, r), s) := Matcher.foldMatchesTo matcher bytes range.start
    (contextEnd searcher matcher bytes range) cache s
    (fun s m => if m.start >= range.end then (s, false) else step s m)
  ((cache, r.mapError toString), s)

/-- Like `Matcher.replaceWithCapturesAt`, but with an end bound: matches starting at or after
`range.end` are not replaced, and `lineTerminator` is appended at the end. `append` writes
one replacement and says whether to go on. -/
def replaceWithCapturesInContext {M Caps Err Cache : Type} [Matcher M Caps Err Cache]
    [Matcher.Captures Caps] {m : Type → Type} [Monad m] (matcher : M) (cache : Cache)
    (bytes lineTerminator : ByteArray) (range : Match) (caps : Caps) (dst : ByteArray)
    (append : Caps → ByteArray → m (Bool × ByteArray)) : m (Cache × Except Err ByteArray) := do
  let step (caps : Caps) : StateT (Nat × ByteArray) m Bool := do
    let mat := Matcher.Captures.asMatch caps
    if mat.start >= range.end then return false
    let (lastMatch, dst) ← get
    let (goOn, dst) ← append caps (dst ++ bytes.extract lastMatch mat.start)
    set (mat.end, dst)
    return goOn
  let ((cache, r), lastMatch, dst) ←
    (Matcher.capturesIterAt matcher bytes range.start caps cache step).run (range.start, dst)
  return (cache, r.map fun () =>
    let «end» := if lastMatch > range.end then bytes.size else min bytes.size range.end
    -- Add back any line terminator.
    dst ++ bytes.extract lastMatch «end» ++ lineTerminator)

/-- The result of the last replacement: the replaced bytes, and where each replacement
occurrence is in them. -/
structure Replacer where
  dst : ByteArray := .empty
  «matches» : Array Match := #[]
  deriving Inhabited

namespace Replacer

def new : Replacer := {}

/-- Replace every match in `haystack[range]` with `replacement`, capture references
interpolated. The result is read with `replacement`. Fails if the matcher does; the cache comes
back either way. -/
def replaceAll {M Caps Err Cache : Type} [Matcher M Caps Err Cache] [Matcher.Captures Caps]
    [ToString Err] (_self : Replacer) (searcher : Searcher) (matcher : M) (cache : Cache)
    (haystack : ByteArray) (range : Match) (replacement : ByteArray) :
    Cache × Except String Replacer :=
  -- See `findIterAtInContext` for why the haystack is cut.
  let (haystack, lineTerminator) :=
    if searcher.multiLineWithMatcher matcher then
      let h := if haystack.size - range.end >= MAX_LOOK_AHEAD then
          haystack.extract 0 (range.end + MAX_LOOK_AHEAD)
        else haystack
      (h, ByteArray.empty)
    else
      -- A single line is searched without its line terminator, or look-around could see it.
      let (lineTerminator, m) := trimLineTerminator searcher haystack (Match.new 0 range.end)
      (haystack.extract 0 m.end, lineTerminator)
  match Matcher.newCaptures matcher with
  | .error e => (cache, .error (toString e))
  | .ok caps =>
    let append (caps : Caps) (dst : ByteArray) : StateM (Array Match) (Bool × ByteArray) := do
      let start := dst.size
      let dst := Matcher.Captures.interpolate caps (Matcher.captureIndex matcher) haystack
        replacement dst
      modify (·.push (Match.new start dst.size))
      return (true, dst)
    let ((cache, r), «matches») := (replaceWithCapturesInContext matcher cache haystack
      lineTerminator range caps .empty append).run #[] |>.run
    (cache, r.mapError toString |>.map fun dst => { dst, «matches» })

/-- The last replacement and its occurrences; `none` if it replaced nothing. -/
def replacement (self : Replacer) : Option (ByteArray × Array Match) :=
  if self.matches.isEmpty then none else some (self.dst, self.matches)

/-- Forget the last replacement. -/
def clear (_self : Replacer) : Replacer := {}

end Replacer

end Leangrep.Printer

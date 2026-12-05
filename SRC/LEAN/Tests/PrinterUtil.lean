import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer.Counter
import CODE.Leangrep.Printer.Path
import CODE.Leangrep.Printer.Stats
import CODE.Leangrep.Os
import Tests.Harness

/-!
Suite `printer-util` (PLAN.md P6.1): `custom_decimal_format` of `util.rs` (its only test),
and checks on `find_iter_at_in_context`, the trimming functions, `PrinterPath`, `PathPrinter`,
`CounterWriter` and `Sunk`, which Rust tests only through the printers; and (P11.8a)
`NiceDuration` and `Stats`, which Rust has no tests for; and (P21.11) the run-first check of
`foldIterAtInContext` against `findIterAtInContext`; and (P21.12) the run-first check of
`foldMatchesInContext` against `foldIterAtInContext`.
-/
namespace Tests.PrinterUtil
open Tests
open Leangrep
open Leangrep.Printer
open Leangrep.Searcher (SinkMatch SinkContext)
open Leangrep.Matcher (Match LineTerminator)
open Leangrep.GrepRegex (RegexMatcher)

def b (s : String) : ByteArray := s.toUTF8

local instance : Repr ByteArray := ⟨fun a _ => repr a.toList⟩

/-- The matches `findIterAtInContext` reports, or `none` on an error. -/
def found (searcher : Searcher) (pattern : String) (bytes : String) (range : Match) :
    Option (List (Nat × Nat)) := Except.toOption do
  let matcher ← (RegexMatcher.new pattern).mapError toString
  let ((_, r), ms) := (findIterAtInContext (m := StateM (Array (Nat × Nat))) searcher matcher
    (Matcher.newCache matcher) (b bytes) range
    fun m => do modify (·.push (m.start, m.end)); pure true).run #[] |>.run
  r.map fun () => ms.toList

def singleLine : Searcher := Searcher.new
def crlfLine : Searcher := ({ lineTerm := .crlf } : Searcher.Config).build
def multiLine : Searcher := ({ multiLine := true } : Searcher.Config).build

/-- `NiceDuration`'s `Display` and `{:0.6}`, from the nanoseconds. The expected texts are what
Rust prints for the same `Duration` (a throwaway program, formatting `secs + nanos / 1e9` with
`{:0.6}`). None is a tie at the seventh decimal: there Rust's `f64` can round down where ours
rounds up (500 ns is `0.000000` in Rust and `0.000001` here, 123,456,500 ns `0.123456` and
`0.123457`), the `ponytail:` in `Util.lean`. -/
def niceDurationChecks : TestM Unit := do
  for (nanos, text) in [(0, "0.000000"), (36296, "0.000036"), (1500000000, "1.500000"),
      (61000000001, "61.000000"), (999999999, "1.000000"), (1, "0.000000"),
      (499, "0.000000"), (1999999, "0.002000"), (123456789, "0.123457"),
      (3600000000000, "3600.000000"), (1000000, "0.001000"), (59999999600, "60.000000"),
      (1500, "0.000002"), (2500, "0.000003"), (1000500, "0.001001")] do
    checkEq s!"NiceDuration.fractionalSeconds {nanos}"
      (NiceDuration.fractionalSeconds ⟨nanos⟩) text
    checkEq s!"NiceDuration display {nanos}" (toString (NiceDuration.mk nanos)) (text ++ "s")
  -- the cases the plan names: 0, 36,296 ns, 1.5 s, and 61 s plus 1 ns
  checkEq "NiceDuration: 0" (toString (NiceDuration.mk 0)) "0.000000s"
  checkEq "NiceDuration: 36,296 ns" (toString (NiceDuration.mk 36296)) "0.000036s"
  checkEq "NiceDuration: 1.5 s" (toString (NiceDuration.mk 1500000000)) "1.500000s"
  checkEq "NiceDuration: 61 s + 1 ns" (toString (NiceDuration.mk 61000000001)) "61.000000s"

/-- `Stats`: `new` is all zero, each `add_*` adds to one statistic, and `+` sums them all. -/
def statsChecks : TestM Unit := do
  checkEq "Stats::new" Stats.new
    { elapsed := ⟨0⟩, searches := 0, searchesWithMatch := 0, bytesSearched := 0,
      bytesPrinted := 0, matchedLines := 0, «matches» := 0 }
  let s := (((((((Stats.new.addElapsed 5).addSearches 1).addSearchesWithMatch 2).addBytesSearched 3
    ).addBytesPrinted 4).addMatchedLines 6).addMatches 7)
  checkEq "Stats add_*" s
    { elapsed := ⟨5⟩, searches := 1, searchesWithMatch := 2, bytesSearched := 3,
      bytesPrinted := 4, matchedLines := 6, «matches» := 7 }
  checkEq "Stats +" (s + s)
    { elapsed := ⟨10⟩, searches := 2, searchesWithMatch := 4, bytesSearched := 6,
      bytesPrinted := 8, matchedLines := 12, «matches» := 14 }
  checkEq "Stats + new" (s + Stats.new) s
  checkEq "Stats add_ twice" ((Stats.new.addMatches 2).addMatches 3).«matches» 5
  -- the clock in `Id`: no time passes
  checkEq "MonadClock Id" (Id.run (MonadClock.monoNanosNow (m := Id))) 0

/-- PLAN.md P18.2d (run first): `isSuffixRange`, which reads one byte of the buffer, gives the answer
of `LineTerminator.isSuffix` on the copied bytes, and `trimLineTerminator` the result of its body
before P18.2d (the test written with the copy): for the terminators `\n`, CRLF and NUL, on buffers
with and without a terminator, for every start and end from 0 to two past the buffer's size (an
end past the buffer is clamped by `extract`; a start past the end gives no bytes). -/
def isSuffixRangeChecks : TestM Unit := do
  let old (searcher : Searcher) (buf : ByteArray) (line : Match) : ByteArray × Match :=
    let lineterm := searcher.lineTerminator
    if lineterm.isSuffix (buf.extract line.start line.end) then
      let e := line.end - 1
      let e := if lineterm.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8 then e - 1 else e
      (buf.extract e line.end, line.withEnd e)
    else (.empty, line)
  let nulLine : Searcher := ({ lineTerm := .byte 0 } : Searcher.Config).build
  let mut comps := 0
  let mut yes := 0
  let mut clamped := 0
  let mut diffs := 0
  for buf in [b "", b "\n", b "a", b "foo\n", b "foo\r\n", b "foo\nbar", b "a\n\nb\n", b "x\x00y\x00",
      b "\r\n\r\n"] do
    for searcher in [singleLine, crlfLine, nulLine] do
      let t := searcher.lineTerminator
      for start in [0:buf.size + 3] do
        for stop in [0:buf.size + 3] do
          let fast := isSuffixRange t buf start stop
          comps := comps + 1
          if fast then yes := yes + 1
          if stop > buf.size then clamped := clamped + 1
          if fast != t.isSuffix (buf.extract start stop) then
            diffs := diffs + 1
            fail "printer-util/isSuffixRange" s!"{repr buf.toList} {repr t} start {start} stop {stop}"
          -- `trimLineTerminator` is asked about lines only: a range (`Match.new` panics on
          -- `start > end`) that does not start between a `\r` and its `\n` (`withEnd` panics).
          if start ≤ stop && !(t.isCrlf && start + 1 == stop) then
            let line := Match.new start stop
            let (t1, m1) := trimLineTerminator searcher buf line
            let (t2, m2) := old searcher buf line
            if t1 != t2 || m1 != m2 then
              diffs := diffs + 1
              fail "printer-util/trimLineTerminator" s!"{repr buf.toList} {repr t} {start} {stop}"
  IO.println s!"  [isSuffixRange] {comps} comparisons ({yes} with the terminator, {clamped} with the end past the buffer)"
  checkEq "printer-util/isSuffixRange/differences" diffs 0
  check s!"printer-util/isSuffixRange/covers comparisons: {comps}, at least 800" (comps ≥ 800)
  check s!"printer-util/isSuffixRange/covers a terminator: {yes}, at least 100" (yes ≥ 100)
  check s!"printer-util/isSuffixRange/covers a clamped end: {clamped}, at least 300" (clamped ≥ 300)

/-- `foldIterAtInContext` against `findIterAtInContext` run in `StateM` (PLAN.md P21.11; the run-first
check of `foldIterAtInContext_eq`, Phase 13 rule 3): for every range of every buffer, each searcher, and a
step that goes on and one that stops at the second match, the same matches and the same result. The cache
has no `==`; the theorem covers it. -/
def foldChecks : TestM Unit := do
  let mut comps := 0
  let mut found := 0
  let mut stopped := 0
  let mut empty := 0
  let mut diffs := 0
  for p in ["e", "a*", "", r"\b", r"[A-Z]\w+", "x|", "(?m)^", "$", "ab|a", r"\w*", "o$|a", "(?s:a.)"] do
    match RegexMatcher.new p with
    | .error e => fail "printer-util/foldIterAtInContext" s!"{p} does not build: {e}"
    | .ok matcher =>
      for buf in [b "", b "e", b "eee\n", b "hello there", b "a aa\n aaa", b "Foo Bar\nbaz", b "x\nxx\n",
          b "ab ab\r\na b", b "😀e😀\n"] do
        for searcher in [singleLine, crlfLine, multiLine] do
          for start in [0:buf.size + 1] do
            for stop in [start:buf.size + 1] do
              for lim in [2, 100] do
                let step (ms : Array Match) (m : Match) : Array Match × Bool := (ms.push m, ms.size + 1 < lim)
                let range := Match.new start stop
                let ((_, r1), s1) := foldIterAtInContext searcher matcher (Matcher.newCache matcher) buf
                  range #[] step
                let ((_, r2), s2) := (findIterAtInContext (m := StateM (Array Match)) searcher matcher
                  (Matcher.newCache matcher) buf range
                  fun m => modifyGet fun s => ((step s m).2, (step s m).1)).run #[] |>.run
                comps := comps + 1
                if !s2.isEmpty then found := found + 1
                if s2.size == lim then stopped := stopped + 1
                if s2.any (fun m => m.start == m.end) then empty := empty + 1
                if s1 != s2 || r1.toOption != r2.toOption then
                  diffs := diffs + 1
                  fail "printer-util/foldIterAtInContext" s!"{p} {repr buf.toList} {start} {stop} {lim}"
  IO.println s!"  [foldIterAtInContext] {comps} comparisons ({found} with a match, {stopped} stopped by the step, {empty} with an empty match)"
  checkEq "printer-util/foldIterAtInContext/differences" diffs 0
  check s!"printer-util/foldIterAtInContext/covers comparisons: {comps}, at least 27000" (comps ≥ 27000)
  check s!"printer-util/foldIterAtInContext/covers a match: {found}, at least 12000" (found ≥ 12000)
  check s!"printer-util/foldIterAtInContext/covers a stop: {stopped}, at least 3500" (stopped ≥ 3500)
  check s!"printer-util/foldIterAtInContext/covers an empty match: {empty}, at least 8000" (empty ≥ 8000)

/-- The prefilter `RegexMatcher`'s `Pre` strategy uses, by name; `core` for the other strategy. -/
def preKind (m : RegexMatcher) : String :=
  match m.regex.strat with
  | .pre p =>
    match p.pre with
    | .memchr _ => "memchr" | .memchr2 .. => "memchr2" | .memchr3 .. => "memchr3" | .memmem _ => "memmem"
    | .byteSet _ => "byteSet" | .rabinKarp .. => "rabinKarp" | .ahoCorasick .. => "ahoCorasick"
  | .core _ => "core"

/-- 70 needles (more than 64: Aho-Corasick), five of them with a line terminator inside. -/
def acPattern : String :=
  "a\ne|\nx|e\n|b\r|x\n|" ++ String.intercalate "|" ((List.range 65).map fun i => s!"w{i}q")

/-- `foldMatchesInContext` against `foldIterAtInContext` (PLAN.md P21.12; the run-first check of
`RegexMatcher.foldMatchesTo_eq` through `foldMatchesInContext_eq`, Phase 13 rule 3): for every range of every
buffer, each searcher, and a step that goes on and one that stops at the second match, the same matches and
the same result, for patterns of every prefilter of the `Pre` strategy and of the other strategy. The cache
has no `==`; the theorem covers it. The memmem, Teddy and Aho-Corasick patterns with a line terminator in a
needle (`\nx`, `a\ne`, `e\n`, `b\r`, `a\ne|e\n|b\r`, `e\ne|\r\na|x\n`, `acPattern`) have needles that straddle a
range's end, where the buffer and the copy differ (those that end in the terminator, one byte past a range that
leaves it out, catch a window one byte too long); and `preLocal` holds for every `Pre` pattern and buffer
(otherwise the override keeps the copy, and the check would pass without testing the buffer). -/
def foldMatchesChecks : TestM Unit := do
  let mut comps := 0
  let mut notLocal := 0
  let mut found := 0
  let mut stopped := 0
  let mut cut := 0
  let mut diffs := 0
  let mut kinds : Array (String × Nat) := #[]
  for p in ["e", "e|x", "e|x|a", "a|b|e|x", "\n", "\r", "e|\r", "\r|\n|x", "[\r\na-c]", "ab", "aa", "ab|ba|e", "a\nx|ee", "foo|bar|baz|hello|there|xyz",
      "\nx", "a\ne", "e\n", "b\r", "a\ne|e\n|b\r", "e\ne|\r\na|x\n", acPattern, "a*", "", r"\b", r"[A-Z]\w+", "(?m)^", "$", "e$", "^e", "(?s:a.)", "x\n"] do
    match RegexMatcher.new p with
    | .error e => fail "printer-util/foldMatchesInContext" s!"{p} does not build: {e}"
    | .ok matcher =>
      let kind := preKind matcher
      let mut n := 0
      for buf in [b "", b "e", b "eee\n", b "hello there", b "a aa\n aaa", b "Foo Bar\nbaz", b "x\nxx\n",
          b "ab ab\r\na b", b "😀e😀\n", b "abba\nee\nfoo bar\n", b "xe\nex\n\nae"] do
        if let .pre pre := matcher.regex.strat then
          if !RegexMatcher.preLocal pre.pre buf then
            notLocal := notLocal + 1
            fail "printer-util/foldMatchesInContext/preLocal" s!"{p} {repr buf.toList}"
        for searcher in [singleLine, crlfLine, multiLine] do
          for start in [0:buf.size + 1] do
            for stop in [start:buf.size + 1] do
              for lim in [2, 100] do
                let step (ms : Array Match) (m : Match) : Array Match × Bool := (ms.push m, ms.size + 1 < lim)
                let range := Match.new start stop
                let ((_, r1), s1) := foldMatchesInContext searcher matcher (Matcher.newCache matcher) buf
                  range #[] step
                let ((_, r2), s2) := foldIterAtInContext searcher matcher (Matcher.newCache matcher) buf
                  range #[] step
                comps := comps + 1
                n := n + 1
                if !s2.isEmpty then found := found + 1
                if s2.size == lim then stopped := stopped + 1
                if contextEnd searcher matcher buf range < buf.size then cut := cut + 1
                if s1 != s2 || r1.toOption != r2.toOption then
                  diffs := diffs + 1
                  fail "printer-util/foldMatchesInContext" s!"{p} {repr buf.toList} {start} {stop} {lim}"
      kinds := match kinds.findIdx? (·.1 == kind) with
        | some i => kinds.modify i fun (k, c) => (k, c + n)
        | none => kinds.push (kind, n)
  IO.println s!"  [foldMatchesInContext] {comps} comparisons ({found} with a match, {stopped} stopped by the step, {cut} cut before the buffer's end); by prefilter: {kinds}"
  checkEq "printer-util/foldMatchesInContext/differences" diffs 0
  checkEq "printer-util/foldMatchesInContext/preLocal false" notLocal 0
  -- `preLocal` for long and periodic needles too, which the comparisons above do not search
  let long := ["abababab", "aaaaaaaaaaaaaaaaaaaaaaaaab", "abcabcabcabd", "zzzzzzzzzzzzzzzzzzzzzzzz", "baaaaaaaab",
    "the quick brown fox jumps", "aab|abab|abcabcabcabd|zzzzzzzzzzzzzzzzzzzzzzzz"]
  let mut longNotLocal : List String := []
  for p in long do
    if let .ok matcher := RegexMatcher.new p then
      if let .pre pre := matcher.regex.strat then
        if !RegexMatcher.preLocal pre.pre (b "hello") then longNotLocal := p :: longNotLocal
  checkEq "printer-util/foldMatchesInContext/preLocal false, long needles" longNotLocal []
  check s!"printer-util/foldMatchesInContext/covers comparisons: {comps}, at least 50000" (comps ≥ 50000)
  check s!"printer-util/foldMatchesInContext/covers a match: {found}, at least 15000" (found ≥ 15000)
  check s!"printer-util/foldMatchesInContext/covers a stop: {stopped}, at least 4000" (stopped ≥ 4000)
  check s!"printer-util/foldMatchesInContext/covers a cut: {cut}, at least 20000" (cut ≥ 20000)
  for k in ["memchr", "memchr2", "memchr3", "memmem", "byteSet", "rabinKarp", "ahoCorasick", "core"] do
    let c := (kinds.find? (·.1 == k)).map (·.2) |>.getD 0
    check s!"printer-util/foldMatchesInContext/covers {k}: {c}, at least 1000" (c ≥ 1000)

def run : TestM Unit := do
  niceDurationChecks
  statsChecks
  -- custom_decimal_format
  for n in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 100, 123, 18446744073709551615] do
    checkEq s!"custom_decimal_format {n}" (String.fromUTF8! (DecimalFormatter.new n)) (toString n)

  -- find_iter_at_in_context: `$` is the end of the text, so it matches before the line
  -- terminator only because a single-line search trims it.
  checkEq "find in context: $ with terminator" (found singleLine "foo$" "foo\n" (.new 0 4))
    (some [(0, 3)])
  checkEq "find in context: $ without terminator" (found singleLine "foo$" "foo" (.new 0 3))
    (some [(0, 3)])
  checkEq "find in context: $ with crlf" (found crlfLine "foo$" "foo\r\n" (.new 0 5))
    (some [(0, 3)])
  checkEq "find in context: $ with lone \\r, lf terminator"
    (found singleLine "foo$" "foo\r\n" (.new 0 5)) (some [])
  checkEq "find in context: \\b at line end" (found singleLine r"o\b" "foo\n" (.new 0 4))
    (some [(2, 3)])
  -- a line in the middle of a buffer: the search starts at the range and ends at its line
  checkEq "find in context: middle line" (found singleLine "o$|a" "foo\nbar\nbaz\n" (.new 4 8))
    (some [(5, 6)])
  checkEq "find in context: several matches" (found singleLine "o" "foo foo\n" (.new 0 8))
    (some [(1, 2), (2, 3), (5, 6), (6, 7)])
  -- multi-line: the terminator is not trimmed, matches past the range are dropped, and the
  -- search sees at most MAX_LOOK_AHEAD bytes past the range
  checkEq "find in context: multi-line keeps terminator"
    (found multiLine "foo$" "foo\n" (.new 0 4)) (some [])
  checkEq "find in context: multi-line drops matches past the range"
    (found multiLine "(?s:foo.)" "foo\nfoo\n" (.new 0 4)) (some [(0, 4)])
  let long (n : Nat) := "foo" ++ String.ofList (List.replicate n 'x') ++ "!"
  checkEq "find in context: look-ahead within the cap"
    (found multiLine "(?s:foo.+!)" (long 127) (.new 0 3)) (some [(0, 131)])
  checkEq "find in context: look-ahead past the cap"
    (found multiLine "(?s:foo.+!)" (long 128) (.new 0 3)) (some [])
  checkEq "find in context: callback stops"
    (let matcher := (RegexMatcher.new "o").toOption.get!
     let ((_, r), n) := (findIterAtInContext (m := StateM Nat) singleLine matcher
       (Matcher.newCache matcher) (b "ooo") (.new 0 3) fun _ => do
       modify (· + 1); pure false).run 0 |>.run
     (r.isOk, n)) (true, 1)

  -- trim_ascii_prefix
  let lf : LineTerminator := .byte '\n'.toUInt8
  checkEq "trim_ascii_prefix spaces" (trimAsciiPrefix lf (b " \t\x0B\x0C\rfoo") (.new 0 8))
    (Match.new 5 8)
  checkEq "trim_ascii_prefix stops at terminator" (trimAsciiPrefix lf (b " \n foo") (.new 0 6))
    (Match.new 1 6)
  checkEq "trim_ascii_prefix crlf stops at \\r" (trimAsciiPrefix .crlf (b " \r\nfoo") (.new 0 6))
    (Match.new 1 6)
  checkEq "trim_ascii_prefix nul terminator trims \\n"
    (trimAsciiPrefix (.byte 0) (b " \n foo") (.new 0 6)) (Match.new 3 6)
  checkEq "trim_ascii_prefix within range" (trimAsciiPrefix lf (b "x   y") (.new 1 3))
    (Match.new 3 3)
  checkEq "trim_ascii_prefix nothing" (trimAsciiPrefix lf (b "foo ") (.new 0 4)) (Match.new 0 4)

  -- trim_line_terminator
  let tlt (s : Searcher) (buf : String) (m : Match) :=
    let (t, m) := trimLineTerminator s (b buf) m
    (String.fromUTF8! t, m)
  checkEq "trim_line_terminator lf" (tlt singleLine "foo\n" (.new 0 4)) ("\n", Match.new 0 3)
  checkEq "trim_line_terminator none" (tlt singleLine "foo" (.new 0 3)) ("", Match.new 0 3)
  checkEq "trim_line_terminator lf keeps \\r" (tlt singleLine "foo\r\n" (.new 0 5))
    ("\n", Match.new 0 4)
  checkEq "trim_line_terminator crlf" (tlt crlfLine "foo\r\n" (.new 0 5)) ("\r\n", Match.new 0 3)
  checkEq "trim_line_terminator crlf lone \\n" (tlt crlfLine "foo\n" (.new 0 4))
    ("\n", Match.new 0 3)
  checkEq "trim_line_terminator crlf only \\r\\n" (tlt crlfLine "\r\n" (.new 0 2))
    ("\r\n", Match.new 0 0)
  checkEq "trim_line_terminator middle line" (tlt singleLine "foo\nbar\n" (.new 4 8))
    ("\n", Match.new 4 7)

  -- PrinterPath and PathPrinter
  checkEq "path no separator" ((PrinterPath.new "a/b/c").withSeparator none).asBytes (b "a/b/c")
  checkEq "path custom separator"
    ((PrinterPath.new "a/b\\c").withSeparator (some '\\'.toUInt8)).asBytes (b "a\\b\\c")
  -- P11.15c: the path is an OS string and the printer writes its bytes (`as_bytes`): a name that
  -- is not UTF-8 comes out as the bytes it has, a valid U+10FFFF as its four bytes.
  checkEq "path bytes not UTF-8"
    (PrinterPath.new (Os.decode (ByteArray.mk #[0x66, 0xFF, 0x2F, 0x80, 0x62]))).asBytes
    (ByteArray.mk #[0x66, 0xFF, 0x2F, 0x80, 0x62])
  checkEq "path bytes U+10FFFF" (PrinterPath.new (Os.decode (ByteArray.mk #[0x61, 0xF4, 0x8F, 0xBF, 0xBF]))).asBytes
    (ByteArray.mk #[0x61, 0xF4, 0x8F, 0xBF, 0xBF])
  checkEq "path bytes separator over bytes not UTF-8"
    ((PrinterPath.new (Os.decode (ByteArray.mk #[0x66, 0xFF, 0x2F, 0x62]))).withSeparator
      (some '#'.toUInt8)).asBytes (ByteArray.mk #[0x66, 0xFF, 0x23, 0x62])
  let pp := ({} : PathPrinterConfig).build {}
  checkEq "path printer default" ((pp.write "a/b").write "c").wtr.bytes (b "a/b\nc\n")
  let pp := ({ separator := some '+'.toUInt8, terminator := 0 } : PathPrinterConfig).build {}
  checkEq "path printer separator and terminator" (pp.write "./a/b").wtr.bytes (b ".+a+b\x00")
  -- With colour (P11.2): `rg --color always --files` prints the first; with no path colour
  -- the resets are still written.
  let pp := ({ colors := .defaultWithColor } : PathPrinterConfig).build { ansi := true }
  checkEq "path printer colour" (pp.write "sherlock").wtr.bytes
    (b "\x1B[0m\x1B[35msherlock\x1B[0m\n")
  let pp := ({} : PathPrinterConfig).build { ansi := true }
  checkEq "path printer colour, no specs" (pp.write "a").wtr.bytes (b "\x1B[0ma\x1B[0m\n")
  let pp := ({ colors := .defaultWithColor } : PathPrinterConfig).build {}
  checkEq "path printer colour specs, no colour writer" (pp.write "a").wtr.bytes (b "a\n")

  -- CounterWriter
  let w := (CounterWriter.new {}).write (b "abc")
  checkEq "counter count" (w.count, w.totalCount) (3, 3)
  let w := (w.resetCount.write (b "de"))
  checkEq "counter after reset" (w.count, w.totalCount, w.wtr.bytes) (2, 5, b "abcde")
  checkEq "counter reset twice" (w.resetCount.resetCount.count, w.resetCount.totalCount) (0, 5)

  -- Sunk
  let sm : SinkMatch := { lineTerm := lf, absoluteByteOffset := 10, lineNumber := some 2
                          buffer := b "foo\nbar\n", bytesRangeInBuffer := .new 4 8 }
  let s := Sunk.fromSinkMatch sm #[.new 0 1] none
  checkEq "sunk from match" (s.bytes, s.absoluteByteOffset, s.lineNumber, s.contextKind,
    s.«matches», s.originalMatches) (b "bar\n", 10, some 2, none, #[.new 0 1], #[.new 0 1])
  let s := Sunk.fromSinkMatch sm #[.new 0 1] (some (b "XYar\n", #[.new 0 2]))
  checkEq "sunk from match, replaced" (s.bytes, s.«matches», s.originalMatches)
    (b "XYar\n", #[.new 0 2], #[.new 0 1])
  let sc : SinkContext := { bytes := b "baz\nqux\n", kind := .after, absoluteByteOffset := 3
                            lineNumber := none }
  let s := Sunk.fromSinkContext sc #[] none
  checkEq "sunk from context" (s.bytes, s.contextKind, s.lineNumber, s.lines '\n'.toUInt8 |>.toArray)
    (b "baz\nqux\n", some .after, none, #[b "baz\n", b "qux\n"])
  checkEq "sunk empty" (Sunk.empty.bytes.size, Sunk.empty.«matches».size) (0, 0)
  isSuffixRangeChecks
  foldChecks
  foldMatchesChecks

end Tests.PrinterUtil

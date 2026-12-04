import CODE.Leangrep.GrepRegex
import CODE.Leangrep.Printer
import CODE.Leangrep.Core.Search
import Tests.Harness
import Tests.ScanLines

/-!
PLAN.md P21.6: `Sink.matchedRun` against its default body, the `matched` calls one a line
(`Sink.matchedRunLines`): for the summary sink of every kind, with and without statistics, on a
single-line and a multi-line searcher, on every range of four small buffers, the answer and the sink
compared (`LeangrepProofs/Printer/Summary.lean` proves them equal); and for `DrainSink` over it, the
writes compared too (`LeangrepProofs/Core/Search.lean`). A sink whose `mayQuit` answers `false` must
answer `true` on every line. Floors keep the suite from passing vacuously.

P21.14: the same for the standard sink (`standardChecks`): a plain sink (`StandardSink.plainRun`)
writes a run at once, which must be the bytes and the sink of the `matched` calls; with and without a
path, a heading, line numbers (`9` crossing to two digits), a path terminator, another field
separator, a search separator and output written before, on every range (empty ones included) of
buffers whose last line has no terminator, under `\n`, CRLF and NUL; and sinks that are not plain
(a byte offset, binary data found under `convert`), which take the default; and runs whose
terminator is not the searcher's, which take it too. The drained sink: the
run's one write is the per-line writes joined (A-75: a run is drained at once).
-/
namespace Tests.SinkRuns
open Tests Leangrep Leangrep.Printer Leangrep.Searcher
open Leangrep.GrepRegex (RegexMatcher RegexMatcherBuilder RegexCache)
open Leangrep.Core.SearchWorker (DrainSink)

abbrev S := SummarySink RegexMatcher RegexCache

def sinkEq (a b : S) : Bool :=
  a.matchCount == b.matchCount && a.stats == b.stats && a.binaryByteOffset == b.binaryByteOffset &&
  a.startTime == b.startTime && a.path.isSome == b.path.isSome &&
  a.summary.wtr.wtr.bytes == b.summary.wtr.wtr.bytes && a.summary.wtr.count == b.summary.wtr.count &&
  a.summary.wtr.priorCount == b.summary.wtr.priorCount &&
  (match a.cache, b.cache with
    | none, none => true
    | some x, some y => Tests.ScanLines.rcEq x y
    | _, _ => false)

def resEq (a b : Except SinkError (Bool × Nat × S)) : Bool :=
  match a, b with
  | .ok (x, i, s), .ok (y, j, t) => x == y && i == j && sinkEq s t
  | .error x, .error y => x == y
  | _, _ => false

structure Tally where
  cases : Nat := 0
  /-- Runs the sink took as one addition. -/
  added : Nat := 0
  /-- Runs it took line by line. -/
  byLine : Nat := 0
  /-- Runs stopped by a `false`. -/
  stopped : Nat := 0
  lines : Nat := 0
  drained : Nat := 0
  bad : Nat := 0
  firstBad : Array String := #[]

def kinds : List (String × SummaryKind) :=
  [("count", .count), ("countMatches", .countMatches), ("pathWithMatch", .pathWithMatch),
   ("pathWithoutMatch", .pathWithoutMatch), ("quietWithMatch", .quietWithMatch),
   ("quietWithoutMatch", .quietWithoutMatch)]

abbrev SS := StandardSink RegexMatcher RegexCache

def stdEq (a b : SS) : Bool :=
  a.matchCount == b.matchCount && a.binaryByteOffset == b.binaryByteOffset && a.stats == b.stats &&
  a.standard.wtr.wtr.bytes == b.standard.wtr.wtr.bytes && a.standard.wtr.count == b.standard.wtr.count &&
  a.standard.wtr.priorCount == b.standard.wtr.priorCount && a.standard.matches == b.standard.matches &&
  a.replacer.replacement == b.replacer.replacement && a.path.isSome == b.path.isSome && a.cache.isSome == b.cache.isSome

def stdResEq (a b : Except SinkError (Bool × Nat × SS)) : Bool :=
  match a, b with
  | .ok (x, i, s), .ok (y, j, t) => x == y && i == j && stdEq s t
  | .error x, .error y => x == y
  | _, _ => false

structure STally where
  cases : Nat := 0
  plain : Nat := 0
  notPlain : Nat := 0
  empty : Nat := 0
  prelude : Nat := 0
  drained : Nat := 0
  /-- Plain runs handed over with another terminator than the searcher's. -/
  mismatch : Nat := 0
  bad : Nat := 0
  firstBad : Array String := #[]

/-- P21.14: the standard sink's `matchedRun` against its default body. -/
def standardChecks (m : RegexMatcher) : TestM Unit := do
  let bufs : List ByteArray :=
    ["foo\nbar foo\n\nfoo foo foo\nlast foo".toUTF8, "foo\r\nx\r\n\r\nfoo\r\n".toUTF8, "a\nb\nc\nd\ne\nf".toUTF8,
     "x\x00yy\x00\x00z".toUTF8, "\n\n".toUTF8]
  let mut tl : STally := {}
  for lt in [Matcher.LineTerminator.byte 10, .crlf, .byte 0] do
    let se : Searcher := ({ lineTerm := lt } : Searcher.Config).build
    let seConv : Searcher := ({ lineTerm := lt, binary := .convert 0 } : Searcher.Config).build
    for withPath in [false, true] do
      for heading in [false, true] do
        for pathTerm in [none, some (0 : UInt8)] do
          for sepF in [":".toUTF8, "--".toUTF8] do
            for sepS in [none, some "##".toUTF8] do
              for (variant, se) in [("plain", se), ("byteOffset", se), ("binary", seConv)] do
                let cfg0 : StandardConfig := {}
                let cfg : StandardConfig := { cfg0 with heading := heading, pathTerminator := pathTerm }
                let cfg : StandardConfig := { cfg with separatorFieldMatch := sepF, separatorSearch := sepS }
                let cfg : StandardConfig := { cfg with byteOffset := variant == "byteOffset" }
                let std := cfg.build {}
                let base : SS := if withPath then std.sinkWithPath m (Matcher.newCache m) "dir/p"
                  else std.sink m (Matcher.newCache m)
                -- 0: nothing written; 1: a line written and drained in this search (`count` > 0);
                -- 2: the same in the search before (`count` 0, `totalCount` > 0: the search separator).
                for written in [0, 1, 2] do
                  let w := (base.standard.wtr.write "w\n".toUTF8).takeOutput.2
                  let s0 : SS := if written == 0 then base else
                    { base with standard := { base.standard with wtr := if written == 1 then w else w.resetCount } }
                  let s0 : SS := if variant == "binary" then { s0 with binaryByteOffset := some 1 } else s0
                  for buf in bufs do
                    for a in [0:buf.size + 1] do
                      for e in [a:buf.size + 1] do
                        -- Ranges of whole lines, as the searcher hands over, and empty ones.
                        if !(a == 0 || buf[a - 1]! == lt.asByte) then continue
                        if !(e == a || e == buf.size || buf[e - 1]! == lt.asByte) then continue
                        for ln in [none, some 5, some 9] do
                          let mat : SinkMatch := { lineTerm := lt, absoluteByteOffset := 100 + a, lineNumber := ln,
                                                   buffer := buf, bytesRangeInBuffer := ⟨a, e⟩ }
                          let x : Except SinkError (Bool × Nat × SS) := Sink.matchedRun (m := Id) s0 se mat
                          let y : Except SinkError (Bool × Nat × SS) :=
                            Sink.matchedRunLines (Sink.matched (m := Id)) se mat (e - a + 1) a ln s0
                          let plain := s0.plainRun se
                          tl := { tl with cases := tl.cases + 1, plain := tl.plain + (if plain then 1 else 0),
                                          notPlain := tl.notPlain + (if plain then 0 else 1),
                                          empty := tl.empty + (if plain && e == a then 1 else 0),
                                          prelude := tl.prelude + (if plain && e > a && s0.standard.wtr.count == 0 &&
                                            (heading || sepS.isSome) then 1 else 0) }
                          if plain == Sink.mayQuit (m := Id) s0 se then
                            tl := { tl with bad := tl.bad + 1, firstBad := tl.firstBad.push "mayQuit is not !plainRun" }
                          if !stdResEq x y then
                            tl := { tl with bad := tl.bad + 1, firstBad := if tl.firstBad.size < 10 then
                              tl.firstBad.push s!"std {variant} path={withPath} heading={heading} pt={pathTerm} sepS={sepS.isSome} written={written} lt={repr lt} buf={repr buf.toList} a={a} e={e} ln={ln}" else tl.firstBad }
                          -- An event whose terminator is not the searcher's takes the default.
                          if plain && e > a then
                            let other : Matcher.LineTerminator := if lt == .byte 10 then .byte 0 else .byte 10
                            let mat' := { mat with lineTerm := other }
                            let x' : Except SinkError (Bool × Nat × SS) := Sink.matchedRun (m := Id) s0 se mat'
                            let y' : Except SinkError (Bool × Nat × SS) :=
                              Sink.matchedRunLines (Sink.matched (m := Id)) se mat' (e - a + 1) a ln s0
                            tl := { tl with mismatch := tl.mismatch + 1 }
                            if !stdResEq x' y' then
                              tl := { tl with bad := tl.bad + 1, firstBad := if tl.firstBad.size < 10 then
                                tl.firstBad.push s!"mismatch lt={repr lt} buf={repr buf.toList} a={a} e={e}" else tl.firstBad }
                          -- Drained: the run's write is the per-line writes joined.
                          if plain && (a + e) % 2 == 0 then
                            let take := fun (sink : SS) =>
                              let (bytes, standard) := sink.standard.takeOutput
                              (bytes, { sink with standard })
                            let w1 ← IO.mkRef ByteArray.empty
                            let w2 ← IO.mkRef ByteArray.empty
                            let d1 ← (Sink.matchedRun (DrainSink.mk s0 take fun b => w1.modify (· ++ b)) se mat :
                              IO (Except SinkError (Bool × Nat × DrainSink SS)))
                            let d2 ← (Sink.matchedRunLines Sink.matched se mat (e - a + 1) a ln
                              (DrainSink.mk s0 take fun b => w2.modify (· ++ b)) : IO (Except SinkError (Bool × Nat × DrainSink SS)))
                            let same := match d1, d2 with
                              | .ok (p, i, u), .ok (q, j, v) => p == q && i == j && stdEq u.inner v.inner
                              | .error p, .error q => p == q
                              | _, _ => false
                            tl := { tl with drained := tl.drained + 1 }
                            if !same || (← w1.get) != (← w2.get) then
                              tl := { tl with bad := tl.bad + 1, firstBad := if tl.firstBad.size < 10 then
                                tl.firstBad.push s!"drain std path={withPath} heading={heading} a={a} e={e} ln={ln}" else tl.firstBad }
  IO.println s!"sink-runs standard: cases {tl.cases}, plain {tl.plain} (empty {tl.empty}, with the search prelude {tl.prelude}), not plain {tl.notPlain}, drained {tl.drained}, another terminator {tl.mismatch}, differ {tl.bad}"
  for x in tl.firstBad do IO.println s!"  {x}"
  check "sink-runs standard differ" (tl.bad == 0)
  check "sink-runs standard floor" (tl.plain ≥ 20000 && tl.notPlain ≥ 20000 && tl.empty ≥ 2000 && tl.prelude ≥ 2000 &&
    tl.drained ≥ 5000 && tl.mismatch ≥ 5000)

def run : TestM Unit := do
  let bufs : List ByteArray :=
    ["foo\nbar foo\n\nfoo foo foo\nlast foo".toUTF8, "foo\r\nx\r\n\r\nfoo foo\r\n".toUTF8, "\n\n\n".toUTF8, "foo".toUTF8]
  -- A line matcher (the searcher is single-line whatever it is told) and one with no terminator.
  let lineM ← match ({ config := { lineTerminator := some (.byte 10) } } : RegexMatcherBuilder).build "foo|^$" with
    | .ok m => pure m
    | .error e => fail "sink-runs" s!"{e}"; return
  let anyM ← match RegexMatcherBuilder.new.build "foo" with
    | .ok m => pure m
    | .error e => fail "sink-runs" s!"{e}"; return
  let mut tl : Tally := {}
  for (kname, kind) in kinds do
    for stats in [false, true] do
      for (mname, m, multi) in [("line", lineM, false), ("multi", anyM, true)] do
        for lt in [Matcher.LineTerminator.byte 10, .crlf] do
          let se : Searcher := ({ multiLine := multi, lineTerm := lt } : Searcher.Config).build
          let s0 : S := { (({ kind, stats } : SummaryConfig).build {}).sinkWithPath m (Matcher.newCache m) "p" with
            matchCount := if stats then 3 else 0 }
          let quits := Sink.mayQuit (m := Id) s0 se
          for buf in bufs do
            for a in [0:buf.size + 1] do
              for e in [a:buf.size + 1] do
                for ln in [none, some 5] do
                  let mat : SinkMatch := { lineTerm := lt, absoluteByteOffset := 100 + a, lineNumber := ln,
                                           buffer := buf, bytesRangeInBuffer := ⟨a, e⟩ }
                  let x : Except SinkError (Bool × Nat × S) := Sink.matchedRun (m := Id) s0 se mat
                  let y : Except SinkError (Bool × Nat × S) :=
                    Sink.matchedRunLines (Sink.matched (m := Id)) se mat (e - a + 1) a ln s0
                  let one := s0.stats.isNone && !s0.multiLine se && !kind.quitEarly
                  tl := { tl with cases := tl.cases + 1, added := tl.added + (if one then 1 else 0),
                                  byLine := tl.byLine + (if one then 0 else 1) }
                  match y with
                  | .ok (more, _, t) =>
                    tl := { tl with lines := tl.lines + (t.matchCount - s0.matchCount),
                                    stopped := tl.stopped + (if more then 0 else 1) }
                    -- A sink that takes runs never answers `false`.
                    if !quits && !more then
                      tl := { tl with bad := tl.bad + 1, firstBad := tl.firstBad.push s!"{kname} stats={stats}: mayQuit false, answered false" }
                  | .error _ => pure ()
                  if !resEq x y then
                    tl := { tl with bad := tl.bad + 1, firstBad :=
                      if tl.firstBad.size < 10 then tl.firstBad.push s!"{kname} stats={stats} {mname} a={a} e={e}" else tl.firstBad }
                  -- The drained sink, with nothing to drain: the same answer, the same sink, the same writes.
                  if ln.isNone && (a + e) % 3 == 0 then
                    let take := fun (sink : S) =>
                      let (bytes, summary) := sink.summary.takeOutput
                      (bytes, { sink with summary })
                    let w1 ← IO.mkRef (#[] : Array ByteArray)
                    let w2 ← IO.mkRef (#[] : Array ByteArray)
                    let run1 : IO (Except SinkError (Bool × Nat × DrainSink S)) :=
                      Sink.matchedRun (DrainSink.mk s0 take fun b => w1.modify (·.push b)) se mat
                    let run2 : IO (Except SinkError (Bool × Nat × DrainSink S)) :=
                      Sink.matchedRunLines Sink.matched se mat (e - a + 1) a ln
                        (DrainSink.mk s0 take fun b => w2.modify (·.push b))
                    let d1 ← run1
                    let d2 ← run2
                    let same := match d1, d2 with
                      | .ok (p, i, u), .ok (q, j, v) => p == q && i == j && sinkEq u.inner v.inner
                      | .error p, .error q => p == q
                      | _, _ => false
                    tl := { tl with drained := tl.drained + 1 }
                    if !same || (← w1.get) != (← w2.get) then
                      tl := { tl with bad := tl.bad + 1, firstBad :=
                        if tl.firstBad.size < 10 then tl.firstBad.push s!"drain {kname} stats={stats} {mname} a={a} e={e}" else tl.firstBad }
  IO.println s!"sink-runs: cases {tl.cases}, one addition {tl.added}, line by line {tl.byLine}, stopped {tl.stopped}, lines {tl.lines}, drained {tl.drained}, differ {tl.bad}"
  for x in tl.firstBad do IO.println s!"  {x}"
  check "sink-runs differ" (tl.bad == 0)
  check "sink-runs floor" (tl.added ≥ 1 && tl.byLine ≥ 1 && tl.stopped ≥ 1 && tl.lines ≥ 1 && tl.drained ≥ 1)
  standardChecks lineM

end Tests.SinkRuns

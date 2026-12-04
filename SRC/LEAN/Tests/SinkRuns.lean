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

end Tests.SinkRuns

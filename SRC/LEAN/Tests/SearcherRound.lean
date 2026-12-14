import Tests.Harness
import CODE.Leangrep.Searcher.Core

/-!
PLAN.md P21.7: `Core.matchByLineFast` (the batched round where `Core.roundKind` names one) against
`Core.matchByLineFastLoop` (the loop it replaces), on the same core: the result and every field of the
core compared (`LeangrepProofs/Searcher/Core.lean` proves them equal). The matcher is not a regex: it
answers from a table, so that its answers are any the theorem allows: a line before the search's
start, in the middle of a line, at or beyond the buffer's end, candidates confirmed and rejected,
errors; its cache is the log of its calls, so equal cores made the same calls in the same order. The
sink records its events and takes runs (`mayQuit` answers `false`). Since P21.13 the cores number
their lines too, the last line counted before, at or after the search's start, so that a run that
begins before it goes line by line (`Core.runByLine`). Floors keep the suite from passing vacuously.
-/
namespace Tests.SearcherRound
open Leangrep Leangrep.Searcher Leangrep.Matcher

def mix (xs : List Nat) : Nat := xs.foldl (fun acc x => (acc * 1000003 + x + 2654435769) % 4294967291) 17

/-- `mode` 0: any answer; 1: nearly every search confirms a line at or just after its start (long
runs); 2: as 0 with errors. `back`: a line before the search's start may be answered; `beyond`: an
offset beyond the buffer's end may be. -/
structure TableMatcher where
  seed : Nat
  mode : Nat
  back : Bool
  beyond : Bool

def hashBytes (b : ByteArray) : Nat := b.foldl (fun acc x => (acc * 257 + x.toNat + 1) % 4294967291) 7

instance : Matcher TableMatcher Unit String (Array Nat) where
  newCache _ := #[]
  findAt _ _ _ cache := (cache.push 3, .ok none)
  newCaptures _ := .ok ()
  shortestMatchAt m hay _ cache :=
    let k := mix [m.seed, hashBytes hay, cache.size]
    let cache := cache.push (hashBytes hay * 4 + 1)
    if m.mode == 2 && k % 23 == 0 then (cache, .error s!"isMatch {k}")
    else (cache, .ok (if k % 3 == 0 then none else some 0))
  findCandidateLineWindow m hay start cache :=
    let k := mix [m.seed, start, cache.size]
    let cache := cache.push (start * 4)
    let j := k / 64
    let inside := start + j % (hay.size - start + 1)
    let any := if !m.back then inside else if m.beyond then j % (hay.size + 4) else j % (hay.size + 1)
    if m.mode == 1 then
      if k % 16 == 0 then (cache, .ok (some (.candidate inside)))
      else if k % 16 == 1 then (cache, .ok (some (.confirmed inside)))
      else (cache, .ok (some (.confirmed (start + j % 2))))
    else
      match k % 16 with
      | 0 => (cache, .ok none)
      | 1 => if m.mode == 2 then (cache, .error s!"find {k}") else (cache, .ok (some (.confirmed inside)))
      | 2 => (cache, .ok (some (.confirmed any)))
      | 3 => (cache, .ok (some (.candidate any)))
      | 4 | 5 | 6 | 7 | 8 | 9 | 10 => (cache, .ok (some (.confirmed inside)))
      | _ => (cache, .ok (some (.candidate inside)))

/-- A sink that records each matching line and takes runs. It keeps the laws of such a sink
(`Sink.TakesRuns`) and no more: a run that is not a range of the buffer is an error. -/
structure RecSink where
  events : Array (Nat × Nat × Nat × Option Nat) := #[]

def RecSink.matched (s : RecSink) (_ : Searcher) (mat : SinkMatch) : Id (Except SinkError (Bool × RecSink)) :=
  let ev := (mat.absoluteByteOffset, mat.bytesRangeInBuffer.start, mat.bytesRangeInBuffer.end, mat.lineNumber)
  pure (.ok (true, { events := s.events.push ev }))

instance : Sink RecSink Id where
  matched := RecSink.matched
  matchedRun s se mat :=
    let r := mat.bytesRangeInBuffer
    if r.start ≤ r.end && r.end ≤ mat.buffer.size then
      Sink.matchedRunLines RecSink.matched se mat (r.len + 1) r.start mat.lineNumber s
    else pure (.error s!"matchedRun: {r.start}..{r.end} is not a range of the buffer")
  mayQuit _ _ := false

abbrev C := Core TableMatcher (Array Nat) RecSink

def coreEq (a b : C) : Bool :=
  a.cache == b.cache && a.sink.events == b.sink.events && a.binary == b.binary && a.pos == b.pos &&
  a.absoluteByteOffset == b.absoluteByteOffset && a.binaryByteOffset == b.binaryByteOffset &&
  a.lineNumber == b.lineNumber && a.lastLineCounted == b.lastLineCounted &&
  a.lastLineVisited == b.lastLineVisited && a.afterContextLeft == b.afterContextLeft &&
  a.hasSunk == b.hasSunk && a.hasMatched == b.hasMatched && a.count == b.count && a.searcher == b.searcher

def resEq (a b : Except SinkError (FastMatchResult × C)) : Bool :=
  match a, b with
  | .ok (x, c), .ok (y, d) => x == y && coreEq c d
  | .error x, .error y => x == y
  | _, _ => false

structure Tally where
  cases : Nat := 0
  rounds : Nat := 0
  inverts : Nat := 0
  loops : Nat := 0
  errors : Nat := 0
  events : Nat := 0
  /-- Events that follow the one before with no gap: lines of one run. -/
  joined : Nat := 0
  /-- Cases whose loop ran out of rounds: more events than the buffer has bytes. -/
  spent : Nat := 0
  /-- Cases a round ran on with lines numbered (P21.13). -/
  numbered : Nat := 0
  bad : Nat := 0
  firstBad : Array String := #[]

def one (buf : ByteArray) (c : C) (tl : Tally) (what : String) : Tally :=
  let a : Except SinkError (FastMatchResult × C) := (Core.matchByLineFast (m := Id) buf c).run
  let b : Except SinkError (FastMatchResult × C) := (Core.matchByLineFastLoop (m := Id) buf c).run
  let tl := { tl with cases := tl.cases + 1 }
  let tl := match Core.roundKind (m := Id) c buf with
    | some false => { tl with rounds := tl.rounds + 1 }
    | some true => { tl with inverts := tl.inverts + 1 }
    | none => { tl with loops := tl.loops + 1 }
  let tl := if (Core.roundKind (m := Id) c buf).isSome && c.lineNumber.isSome then
    { tl with numbered := tl.numbered + 1 } else tl
  -- What the loop did, counted where a round ran.
  let tl := if (Core.roundKind (m := Id) c buf).isNone then tl else match b with
    | .error _ => { tl with errors := tl.errors + 1 }
    | .ok (_, d) => Id.run do
      let ev := d.sink.events
      let new := ev.size - c.sink.events.size
      let mut joined := 0
      for i in [c.sink.events.size + 1:ev.size] do
        if ev[i]!.2.1 == ev[i - 1]!.2.2.1 then joined := joined + 1
      return { tl with events := tl.events + new, joined := tl.joined + joined,
                       spent := tl.spent + (if new > buf.size then 1 else 0) }
  if resEq a b then tl else
    { tl with bad := tl.bad + 1, firstBad := if tl.firstBad.size < 10 then tl.firstBad.push what else tl.firstBad }

/-- Every start the searcher has on `buf` and some it has not: each position, counts and flags set.
The loop panics on two answers no matcher gives, and the test driver aborts on a panic, so without
`wild` the table has neither: an offset beyond the buffer's end (`Lines.locate` reads the byte before
it), and, with `--invert-match`, a line that starts before the search (`Match.new`), which a search
that begins inside a line also meets. -/
def onBuffer (buf0 : ByteArray) (seeds : Nat) (tl : Tally) (name : String) (wild : Bool := false) : Tally := Id.run do
  let mut tl := tl
  for seed in [0:seeds] do
    for mode in [0, 1, 2] do
      for invert in [false, true] do
        -- One seed in three searches the same lines ended with NUL: no round runs there.
        let nul := seed % 3 == 0
        let lineTerm : Matcher.LineTerminator := if nul then .byte 0 else .byte 10
        let buf := if nul then ByteArray.mk (buf0.data.map fun x => if x == 10 then 0 else x) else buf0
        let searcher : Searcher := { config := { invertMatch := invert, lineNumber := false, lineTerm } }
        let m : TableMatcher := { seed := seed * 7 + mode, mode, back := wild || !invert, beyond := wild }
        for pos in [0:buf.size + 2] do
          if !wild && invert && 0 < pos && pos < buf.size && buf[pos - 1]! != lineTerm.asByte then continue
          let dirty := (seed + pos) % 3 == 0
          -- Lines numbered or not (P21.13), the last line counted before, at or after the start.
          let (lineNumber, lastLineCounted) := match (seed * 5 + pos) % 6 with
            | 0 => ((none : Option Nat), 0)
            | 1 => (some 1, 0)
            | 2 => (some 5, pos)
            | 3 => (some 9, min (pos + 3) buf.size)
            | 4 => (some 2, buf.size)
            | _ => (some 4, pos / 2)
          let c : C := { Core.new searcher m (if dirty then #[5, 5] else #[]) ({} : RecSink) false with
            pos, absoluteByteOffset := if dirty then 1000 else 0, count := if dirty then 7 else 0,
            hasSunk := dirty, hasMatched := (seed + pos) % 2 == 0,
            lastLineVisited := if dirty then pos else 0, lineNumber, lastLineCounted }
          tl := one buf c tl s!"{name} seed={seed} mode={mode} invert={invert} pos={pos}"
  return tl

def run : TestM Unit := do
  let mut tl : Tally := {}
  -- Every buffer of at most six bytes over a letter and the terminator: empty lines, no last terminator.
  for len in [0:7] do
    for code in [0:2 ^ len] do
      let buf := ByteArray.mk ((Array.range len).map fun i => if (code >>> i) % 2 == 1 then 10 else 97)
      tl := onBuffer buf 12 tl s!"len={len} code={code}"
  -- Longer buffers, lines of 0 to 4 bytes.
  let mut g : Rng := {}
  for n in [0:150] do
    let mut bytes : Array UInt8 := #[]
    let (lines, g1) := g.below 14
    g := g1
    for _ in [0:lines + 1] do
      let (w, g2) := g.below 5
      g := g2
      for _ in [0:w] do bytes := bytes.push 98
      bytes := bytes.push 10
    let (cut, g3) := g.below 2
    g := g3
    let buf := ByteArray.mk (if cut == 1 then bytes.pop else bytes)
    tl := onBuffer buf 6 tl s!"long {n}"
  IO.println s!"searcher-round: cases {tl.cases}, rounds {tl.rounds}, invert rounds {tl.inverts}, loop only {tl.loops}, errors {tl.errors}, events {tl.events}, joined {tl.joined}, out of rounds {tl.spent}, numbered {tl.numbered}, differ {tl.bad}"
  for x in tl.firstBad do IO.println s!"  {x}"
  check "searcher-round differ" (tl.bad == 0)
  check "searcher-round floor" (tl.rounds ≥ 20000 && tl.inverts ≥ 20000 && tl.loops ≥ 80000 && tl.errors ≥ 2000 &&
    tl.events ≥ 80000 && tl.joined ≥ 40000 && tl.spent ≥ 3 && tl.numbered ≥ 40000)

end Tests.SearcherRound

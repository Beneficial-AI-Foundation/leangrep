import CODE.Leangrep.Searcher.Sink
import Tests.Harness

/-!
Suite `searcher-lines` (PLAN.md P5.1): the 10 tests of `ripgrep/crates/searcher/src/lines.rs`,
plus checks on `without_terminator`, `LineIter` and `SinkMatch.lines`.
-/
namespace Tests.SearcherLines
open Leangrep
open Leangrep.Searcher

def nl : UInt8 := '\n'.toUInt8

def SHERLOCK : String :=
  "For the Doctor Watsons of this world, as opposed to the Sherlock\n" ++
  "Holmeses, success in the province of detective work must always\n" ++
  "be, to a very large extent, the result of luck. Sherlock Holmes\n" ++
  "can extract a clew from a wisp of straw or a flake of cigar ash;\n" ++
  "but Doctor Watson has to have it taken out for him and dusted,\n" ++
  "and exhibited clearly, with a label attached."

def m (start «end» : Nat) : Matcher.Match := Matcher.Match.new start «end»

def lineRanges (text : String) : Array Matcher.Match := Id.run do
  let bytes := text.toUTF8
  let mut out := #[]
  for r in (LineStep.new nl 0 bytes.size).matches bytes do out := out.push r
  return out

def lines (text : String) : Array String :=
  let bytes := text.toUTF8
  (lineRanges text).map fun r => String.fromUTF8! (bytes.extract r.start r.end)

def prev (text : String) (pos count : Nat) : Nat := Lines.precedingByPos text.toUTF8 pos nl count

def loc (text : String) (start «end» : Nat) : Matcher.Match :=
  Lines.locate text.toUTF8 nl (m start «end»)

def lineCount : TestM Unit := do
  checkEq "line_count 1" (Lines.count "".toUTF8 nl) 0
  checkEq "line_count 2" (Lines.count "\n".toUTF8 nl) 1
  checkEq "line_count 3" (Lines.count "\n\n".toUTF8 nl) 2
  checkEq "line_count 4" (Lines.count "a\nb\nc".toUTF8 nl) 2

def lineLocate : TestM Unit := do
  let t := SHERLOCK
  let l := lineRanges t
  checkEq "line_locate 1" (loc t l[0]!.start l[0]!.end) (m l[0]!.start l[0]!.end)
  checkEq "line_locate 2" (loc t (l[0]!.start + 1) l[0]!.end) (m l[0]!.start l[0]!.end)
  checkEq "line_locate 3" (loc t (l[0]!.end - 1) l[0]!.end) (m l[0]!.start l[0]!.end)
  checkEq "line_locate 4" (loc t l[0]!.end l[0]!.end) (m l[1]!.start l[1]!.end)
  checkEq "line_locate 5" (loc t l[5]!.start l[5]!.end) (m l[5]!.start l[5]!.end)
  checkEq "line_locate 6" (loc t (l[5]!.start + 1) l[5]!.end) (m l[5]!.start l[5]!.end)
  checkEq "line_locate 7" (loc t (l[5]!.end - 1) l[5]!.end) (m l[5]!.start l[5]!.end)
  checkEq "line_locate 8" (loc t l[5]!.end l[5]!.end) (m l[5]!.start l[5]!.end)

def lineLocateWeird : TestM Unit := do
  let cases : List (String × Nat × Nat × Nat × Nat) := [
    ("", 0, 0, 0, 0),
    ("\n", 0, 1, 0, 1), ("\n", 1, 1, 1, 1),
    ("\n\n", 0, 0, 0, 1), ("\n\n", 0, 1, 0, 1), ("\n\n", 1, 1, 1, 2), ("\n\n", 1, 2, 1, 2),
    ("\n\n", 2, 2, 2, 2),
    ("a\nb\nc", 0, 1, 0, 2), ("a\nb\nc", 1, 2, 0, 2), ("a\nb\nc", 2, 3, 2, 4),
    ("a\nb\nc", 3, 4, 2, 4), ("a\nb\nc", 4, 5, 4, 5), ("a\nb\nc", 5, 5, 4, 5)]
  for (t, s, e, es, ee) in cases do
    checkEq s!"line_locate_weird {repr t} {s} {e}" (loc t s e) (m es ee)

def lineIter : TestM Unit := do
  let cases : List (String × Array String) := [
    ("abc", #["abc"]),
    ("abc\n", #["abc\n"]), ("abc\nxyz", #["abc\n", "xyz"]), ("abc\nxyz\n", #["abc\n", "xyz\n"]),
    ("abc\n\n", #["abc\n", "\n"]), ("abc\n\n\n", #["abc\n", "\n", "\n"]),
    ("abc\n\nxyz", #["abc\n", "\n", "xyz"]), ("abc\n\nxyz\n", #["abc\n", "\n", "xyz\n"]),
    ("abc\nxyz\n\n", #["abc\n", "xyz\n", "\n"]),
    ("\n", #["\n"]), ("", #[])]
  for (t, expected) in cases do
    checkEq s!"line_iter {repr t}" (lines t) expected

def lineIterEmpty : TestM Unit := do
  checkEq "line_iter_empty" ((LineStep.new nl 0 0).next "abc".toUTF8).isNone true

def precedingLinesDoc : TestM Unit := do
  let bytes := "abc\nxyz\n".toUTF8
  checkEq "preceding_lines_doc 1" (Lines.precedingByPos bytes 7 nl 0) 4
  checkEq "preceding_lines_doc 2" (Lines.precedingByPos bytes 8 nl 0) 4
  checkEq "preceding_lines_doc 3" (Lines.precedingByPos bytes 7 nl 1) 0
  checkEq "preceding_lines_doc 4" (Lines.precedingByPos bytes 8 nl 1) 0

def precedingLinesSherlock : TestM Unit := do
  let t := SHERLOCK
  let l := lineRanges t
  let n := "preceding_lines_sherlock"
  checkEq s!"{n} 1" (prev t 0 0) 0
  checkEq s!"{n} 2" (prev t 1 0) 0
  checkEq s!"{n} 3" (prev t (l[0]!.end - 1) 0) 0
  checkEq s!"{n} 4" (prev t l[0]!.end 0) l[0]!.start
  checkEq s!"{n} 5" (prev t (l[0]!.end + 1) 0) l[1]!.start
  checkEq s!"{n} 6" (prev t 0 1) 0
  checkEq s!"{n} 7" (prev t 0 2) 0
  checkEq s!"{n} 8" (prev t 1 1) 0
  checkEq s!"{n} 9" (prev t 1 2) 0
  checkEq s!"{n} 10" (prev t (l[0]!.end - 1) 1) 0
  checkEq s!"{n} 11" (prev t (l[0]!.end - 1) 2) 0
  checkEq s!"{n} 12" (prev t l[0]!.end 1) 0
  checkEq s!"{n} 13" (prev t l[0]!.end 2) 0
  checkEq s!"{n} 14" (prev t (l[4]!.end - 1) 1) l[3]!.start
  checkEq s!"{n} 15" (prev t l[4]!.end 1) l[3]!.start
  checkEq s!"{n} 16" (prev t (l[4]!.end + 1) 1) l[4]!.start
  checkEq s!"{n} 17" (prev t l[5]!.end 0) l[5]!.start
  checkEq s!"{n} 18" (prev t (l[5]!.end - 1) 0) l[5]!.start
  checkEq s!"{n} 19" (prev t l[5]!.end 1) l[4]!.start
  checkEq s!"{n} 20" (prev t l[5]!.end 5) l[0]!.start

/-- `(pos, count, expected line index)` triples, checked as `prev t pos count = l[i].start`. -/
def checkPrev (name t : String) (cases : List (Nat × Nat × Nat)) : TestM Unit := do
  let l := lineRanges t
  let mut k := 1
  for (pos, count, i) in cases do
    checkEq s!"{name} {k}" (prev t pos count) l[i]!.start
    k := k + 1

def precedingLinesShort : TestM Unit := do
  let t := "a\nb\nc\nd\ne\nf\n"
  let l := lineRanges t
  checkEq "preceding_lines_short len" t.utf8ByteSize 12
  let e5 := l[5]!.end
  let s5 := l[5]!.start
  checkPrev "preceding_lines_short" t [
    (e5, 0, 5), (e5, 1, 4), (e5, 2, 3), (e5, 3, 2), (e5, 4, 1), (e5, 5, 0), (e5, 6, 0),
    (e5 - 1, 0, 5), (e5 - 1, 1, 4), (e5 - 1, 2, 3), (e5 - 1, 3, 2), (e5 - 1, 4, 1),
    (e5 - 1, 5, 0), (e5 - 1, 6, 0),
    (s5, 0, 4), (s5, 1, 3), (s5, 2, 2), (s5, 3, 1), (s5, 4, 0), (s5, 5, 0),
    (l[4]!.end - 1, 1, 3), (l[4]!.start, 1, 2),
    (l[3]!.end - 1, 1, 2), (l[3]!.start, 1, 1),
    (l[2]!.end - 1, 1, 1), (l[2]!.start, 1, 0),
    (l[1]!.end - 1, 1, 0), (l[1]!.start, 1, 0),
    (l[0]!.end - 1, 1, 0), (l[0]!.start, 1, 0)]

def precedingEmptyCases (l : Array Matcher.Match) : List (Nat × Nat × Nat) :=
  let e5 := l[5]!.end
  [(l[0]!.end, 0, 0), (l[0]!.end, 1, 0), (l[1]!.end, 0, 1), (l[1]!.end, 1, 0),
   (e5, 0, 5), (e5, 1, 4), (e5, 2, 3), (e5, 3, 2), (e5, 4, 1), (e5, 5, 0), (e5, 6, 0)]

def precedingLinesEmpty1 : TestM Unit := do
  let t := "\n\n\nd\ne\nf\n"
  checkEq "preceding_lines_empty1 len" t.utf8ByteSize 9
  checkPrev "preceding_lines_empty1" t (precedingEmptyCases (lineRanges t))

def precedingLinesEmpty2 : TestM Unit := do
  let t := "a\n\n\nd\ne\nf\n"
  checkEq "preceding_lines_empty2 len" t.utf8ByteSize 10
  checkPrev "preceding_lines_empty2" t (precedingEmptyCases (lineRanges t))

/-- Not Rust tests: `without_terminator`, `preceding`, `LineIter` and `SinkMatch.lines`. -/
def extra : TestM Unit := do
  let wt (s : String) (lt : Matcher.LineTerminator) :=
    String.fromUTF8! (Lines.withoutTerminator s.toUTF8 lt)
  checkEq "without_terminator lf" (wt "abc\n" (.byte nl)) "abc"
  checkEq "without_terminator none" (wt "abc" (.byte nl)) "abc"
  checkEq "without_terminator empty" (wt "" (.byte nl)) ""
  checkEq "without_terminator crlf" (wt "abc\r\n" .crlf) "abc"
  checkEq "without_terminator crlf bare lf" (wt "abc\n" .crlf) "abc\n"
  checkEq "without_terminator crlf only" (wt "\r\n" .crlf) ""
  checkEq "without_terminator nul" (wt "a\x00" (.byte 0)) "a"
  checkEq "preceding" (Lines.preceding "a\nb\nc\n".toUTF8 nl 1) 2
  checkEq "preceding no terminator" (Lines.preceding "a\nb\nc".toUTF8 nl 0) 4
  checkEq "locate nul" (Lines.locate "a\x00bc\x00d".toUTF8 0 (m 3 3)) (m 2 5)
  let it := LineIter.new nl "x\n\ny".toUTF8
  checkEq "LineIter" (it.toArray.map String.fromUTF8!) #["x\n", "\n", "y"]
  -- `Iterator::count`, used for `matched_lines` of the statistics
  checkEq "LineIter.count" it.count 3
  checkEq "LineIter.count empty" (LineIter.new nl .empty).count 0
  checkEq "LineIter.count one terminator" (LineIter.new nl "\n".toUTF8).count 1
  checkEq "LineIter.count no terminator" (LineIter.new nl "abc".toUTF8).count 1
  checkEq "LineIter.count agrees with toArray" (LineIter.new nl "a\nb\n\n\nc\n".toUTF8).count
    (LineIter.new nl "a\nb\n\n\nc\n".toUTF8).toArray.size
  let sm : SinkMatch := {
    lineTerm := .byte nl, absoluteByteOffset := 0, lineNumber := none,
    buffer := "zz\nab\ncd\nzz".toUTF8, bytesRangeInBuffer := m 3 9 }
  checkEq "SinkMatch.lines" (sm.lines.toArray.map String.fromUTF8!) #["ab\n", "cd\n"]
  let smCrlf := { sm with lineTerm := .crlf, buffer := "ab\r\ncd\r\n".toUTF8,
                          bytesRangeInBuffer := m 0 8 }
  checkEq "SinkMatch.lines crlf" (smCrlf.lines.toArray.map String.fromUTF8!) #["ab\r\n", "cd\r\n"]

/-- Every haystack of 0 to 8 bytes over the terminator and one other byte (511). -/
def lineHaystacks : List ByteArray := Id.run do
  let mut out : List ByteArray := [ByteArray.empty]
  let mut layer : List (List UInt8) := [[]]
  for _ in [0:8] do
    layer := layer.flatMap fun l => [nl :: l, 'a'.toUInt8 :: l]
    out := out ++ layer.map fun l => ⟨l.toArray⟩
  return out

/-- `IsLine` of `LeangrepProofs/Searcher/Lines.lean` (P13.10), as a `Bool`. -/
def isLineB (t : UInt8) (bytes : ByteArray) (stop s e : Nat) : Bool :=
  decide (s < e) && decide (e ≤ stop) &&
    (List.range e).all (fun j => !(decide (s ≤ j) && decide (j + 1 < e)) || bytes[j]! != t) &&
    (bytes[e - 1]! == t || e == stop)

/-- P13.10: the right-hand sides of `LineStep.next_spec` and `locate_zero_spec`, as `Bool`s, on every
haystack of 0 to 8 bytes over the terminator and one other byte: `locate` (on `Match.zero i`) for
every `i` in the buffer, `next` for every `pos` and `end` in the buffer. -/
def lineSpecs : TestM Unit := do
  let hs := lineHaystacks
  check "line_specs haystacks" (hs.length == 511)
  for bytes in hs do
    for i in [0:bytes.size] do
      let l := Lines.locate bytes nl (Matcher.Match.zero i)
      check s!"locate_zero_spec {bytes.toList} {i}"
        (decide (l.start ≤ i) && decide (i < l.end) && isLineB nl bytes bytes.size l.start l.end &&
          (l.start == 0 || bytes[l.start - 1]! == nl))
    for pos in [0:bytes.size + 1] do
      for e in [0:bytes.size + 1] do
        let st : LineStep := LineStep.new nl pos e
        let ok := match st.next bytes with
          | none => decide (st.end ≤ st.pos)
          | some ((s, e'), st') =>
            !decide (st.end ≤ st.pos) && s == st.pos && isLineB st.lineTerm bytes st.end s e' &&
              st' == { st with pos := e' }
        check s!"next_spec {bytes.toList} {pos} {e}" ok

/-- P13.11: `countRange` against the right-hand side of `countRange_eq`, on every haystack of 0 to 8
bytes over the terminator and one other byte, for every `start` and `stop` in 0..10 (511 * 121 =
61,831 comparisons); and `count` against the right-hand side of `count_eq` (511 more). -/
def lineCountRange : TestM Unit := do
  let hs := lineHaystacks
  for bytes in hs do
    for start in [0:11] do
      for stop in [0:11] do
        let rhs := ((List.range (min stop bytes.size - start)).filter
          fun d => bytes[start + d]! == nl).length
        checkEq s!"countRange_eq {bytes.toList} {start} {stop}"
          (Lines.countRange bytes nl start stop) rhs
    let rhs := ((List.range bytes.size).filter fun i => bytes[i]! == nl).length
    checkEq s!"count_eq {bytes.toList}" (Lines.count bytes nl) rhs

/-- P21.2: `countRange` is `countFromWords`, eight bytes a step. Haystacks of 0 to 40 bytes whose
bytes come from the values the word step could confuse with the terminator `0x0a` (`0x8a`: the
same low seven bits; `0x0b`, `0x09`: one off; `0x00`, `0x80`, `0xff`, `0x7f`), with terminators
at every residue, each on every range that starts in its first 9 bytes: the count against a
count byte by byte, and `countFromWords` against `countFrom`. -/
def lineCountWords : TestM Unit := do
  let vals : Array UInt8 := #[nl, 0x8a, 0x0b, 0x09, 0x00, 0x80, 0xff, 0x7f, nl, 0x61]
  let mut n := 0
  for len in [0:41] do
    for seed in [0:7] do
      let bytes : ByteArray := ⟨(Array.range len).map fun k => vals[(k * (seed + 1) + seed * k * k) % vals.size]!⟩
      for start in [0:min 9 (len + 1)] do
        for stop in [len - min len 9:len + 1] do
          let rhs := ((List.range (min stop bytes.size - start)).filter fun d => bytes[start + d]! == nl).length
          if Lines.countRange bytes nl start stop != rhs then
            check s!"countRange words {bytes.toList} {start} {stop}" false
          n := n + 1
      if h : bytes.size.toUSize.toNat ≤ bytes.size then
        if Lines.countFromWords nl bytes 0 bytes.size.toUSize h 5 != Lines.countFrom nl bytes 0 bytes.size.toUSize h 5 then
          check s!"countFromWords_eq {bytes.toList}" false
        n := n + 1
  check s!"countFromWords: at least 10000 comparisons ({n})" (n ≥ 10000)

def run : TestM Unit := do
  lineCount
  lineLocate
  lineLocateWeird
  lineIter
  lineIterEmpty
  precedingLinesDoc
  precedingLinesSherlock
  precedingLinesShort
  precedingLinesEmpty1
  precedingLinesEmpty2
  extra
  lineSpecs
  lineCountRange
  lineCountWords

end Tests.SearcherLines

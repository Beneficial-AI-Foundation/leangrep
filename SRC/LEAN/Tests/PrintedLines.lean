import Tests.Harness
import CODE.Leangrep.Searcher
import CODE.Leangrep.Printer.Standard
import CODE.Leangrep.GrepRegex.Matcher
import Tests.RegexSpec

/-!
Suite `printed-lines` (PLAN.md P22.1; DECISIONS.md PR-75, A-89): the planned PRIMARY spec
`printed_lines_are_matching_lines` run before it is proved. A plain search through
`Searcher.searchReaderWith`, as the program reads a file (a line buffer behind a reader), with the
standard printer's plain sink, writes exactly `GrepRegex.printedLinesB` of the input: each line whose
content the matcher's HIR (`ConfiguredHIR.searchHir`) matches, in order, with its terminator. Run for
six matcher configurations (without and with rg's line terminator, which turns the fast path on, and
`-w`, `-x`), 16 patterns (haystack and line anchors, empty matches, word boundaries, Unicode), inputs
from empty to over 64 KiB, five ways of splitting the reads (`Searcher.ScheduleReader`), and line
buffers of 16 and 64 bytes besides the default one (rolling, and lines longer than the buffer).

The runnable statement (`printedLinesB` and the definitions it needs) is the block between `BEGIN
printedLinesB` and `END printedLinesB`, one text here and in `SPEC/LeangrepSpec/Defs/Searcher/Printed.lean`
(`scripts/lint.sh` compares them); `Hir.matchEndsB` is suite `regex-spec`'s copy.

The control: the same comparison against a wrong statement (the matcher run on lines with their
terminator) must find differences, so the comparison can fail.
-/
-- BEGIN printedLinesB
namespace Leangrep.Searcher

/-- The lines of the bytes `bs` for the terminator `t`, each with its terminator if it has one; `cur` is
the current line so far, reversed. -/
def splitLinesAux (t : UInt8) : List UInt8 → List UInt8 → List (List UInt8)
  | cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | cur, b :: bs => if b = t then (b :: cur).reverse :: splitLinesAux t [] bs else splitLinesAux t (b :: cur) bs

/-- The lines of `bytes` for the terminator `t`, in order, each with its terminator if it has one (the
last may have none). Their concatenation is `bytes`. -/
def splitLines (t : UInt8) (bytes : ByteArray) : List ByteArray :=
  (splitLinesAux t [] bytes.toList).map fun l => ⟨l.toArray⟩

/-- A line without its terminator. -/
def lineContent (t : UInt8) (line : ByteArray) : ByteArray :=
  if line.size > 0 ∧ line[line.size - 1]! = t then line.extract 0 (line.size - 1) else line

/-- A line as plain output prints it: its content and the terminator (added if the line has none). -/
def lineWithTerminator (t : UInt8) (line : ByteArray) : ByteArray :=
  lineContent t line ++ ByteArray.mk #[t]

/-- A reader of `bytes` whose `i`-th read returns the next `min n (max 1 (sched i))` bytes (`n` the
size asked for), and nothing once all are read: every way of returning between 1 and `n` bytes a
read, until the end, is one `sched`. -/
structure ScheduleReader where
  bytes : ByteArray
  sched : Nat → Nat
  pos : Nat := 0
  reads : Nat := 0

instance : Reader ScheduleReader Id where
  read r n :=
    let stop := min r.bytes.size (r.pos + min n (max 1 (r.sched r.reads)))
    .ok (r.bytes.extract r.pos stop, { r with pos := stop, reads := r.reads + 1 })

end Leangrep.Searcher

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax

/-- The HIR the matcher searches with: the configured HIR, made whole-line (`-x`) or word (`-w`) when
the configuration says so (as `matcher_built_from_patterns` states it). -/
def ConfiguredHIR.searchHir (chir : ConfiguredHIR) : Hir :=
  if chir.config.wholeLine then chir.intoWholeLine.hir
  else if chir.config.word then chir.intoWord.hir else chir.hir

/-- The runnable form of `LineMatches` (`Hir.matchEndsB` decides `Matches`: `matchEndsB_iff`). -/
def lineMatchesB (hir : Hir) (line : ByteArray) : Bool :=
  (List.range (line.size + 1)).any fun s => (Hir.matchEndsB {} line 0 hir s).any (· ≤ line.size)

/-- The runnable form of `printedLines`. -/
def printedLinesB (hir : Hir) (t : UInt8) (input : ByteArray) : ByteArray :=
  ((Searcher.splitLines t input).filter fun l => lineMatchesB hir (Searcher.lineContent t l)).foldl
    (fun out l => out ++ Searcher.lineWithTerminator t l) .empty

end Leangrep.GrepRegex
-- END printedLinesB

namespace Tests.PrintedLines
open Leangrep Leangrep.Searcher Leangrep.Printer Leangrep.GrepRegex

def builders : List RegexMatcherBuilder :=
  [{}, { config := { lineTerminator := some (.byte 10) } },
   { config := { lineTerminator := some (.byte 10), word := true } },
   { config := { lineTerminator := some (.byte 10), wholeLine := true } },
   { config := { word := true } }, { config := { wholeLine := true } },
   { config := { lineTerminator := some (.byte 10), crlf := true } }, { config := { crlf := true } },
   { config := { lineTerminator := some (.byte 10), caseInsensitive := true } },
   { config := { lineTerminator := some (.byte 10), fixedStrings := true } },
   -- The CLI's own configuration (`HiArgs.matcherBuilder`: `multiLine` always on), plain and with `-w`.
   { config := { lineTerminator := some (.byte 10), multiLine := true } },
   { config := { lineTerminator := some (.byte 10), multiLine := true, word := true } }]

def patterns : List String :=
  ["foo", "\\Afoo", "foo\\z", "(?-m)^foo", "(?-m)foo$", "^$", "x*", "^foo$", "\\bfoo\\b", "$",
   "(?s).foo", "a+", "[^a]", "\\B", "\\w+", "é", "FOO", "(?mR)$", "(?R)[ab]\\r$", "(?R)a$"]

/-- More than 64 KiB of short lines, then a long line and a last line without a terminator. -/
def big : ByteArray := Id.run do
  let mut s := ByteArray.empty
  for i in [0:9000] do s := s ++ (if i % 7 == 0 then s!"line {i} foo\n" else s!"line {i}\n").toUTF8
  return s ++ ⟨Array.replicate 300 97⟩ ++ "foo\nfoo\n\ntail foo".toUTF8

def small : ByteArray :=
  ("foo\n" ++ String.ofList (List.replicate 150 'a') ++ "foo\nbar\n\nfoo bar\n" ++
    String.ofList (List.replicate 90 'b') ++ "\nx foo é").toUTF8

def inputs : List ByteArray :=
  ["foo\nfoo\nbar foo\nfoo bar\n\n\nx\n".toUTF8, "foo\r\nbar foo\r\n\r\nfoo\r\n".toUTF8, "foo\nbar\nfoo".toUTF8,
   "".toUTF8, "\n".toUTF8, "foo".toUTF8, "é\néé foo\n".toUTF8, "a\r\nb\r\nab\r\n\r\nba\r".toUTF8, small, big]

def schedules : List (Array Nat) := [#[1 <<< 30], #[1], #[3, 7, 1], #[8192], #[65536, 5]]

/-- Inputs that start with a byte-order mark. -/
def bomInputs : List ByteArray :=
  [⟨#[0xEF, 0xBB, 0xBF]⟩ ++ "foo\nbar\n".toUTF8, ⟨#[0xFF, 0xFE]⟩ ++ "foo\nbar\n".toUTF8,
   ⟨#[0xFE, 0xFF]⟩ ++ "foo\nbar\n".toUTF8, ⟨#[0xFF, 0xFE, 0x66, 0x00, 0x6F, 0x00, 0x6F, 0x00, 0x0A, 0x00]⟩]

/-- The statement's hypothesis `NoCRLFAnchor`, runnable. -/
def noCRLFAnchor (hir : RegexSyntax.Hir) : Bool :=
  !hir.properties.lookSet.contains .startCRLF && !hir.properties.lookSet.contains .endCRLF

/-- What the plain search writes, through `searchReaderWith` with a fresh plain standard sink; the line
buffer of `capacity` bytes, or the searcher's own. -/
def searched (b : RegexMatcherBuilder) (pat : String) (input : ByteArray) (sched : Array Nat)
    (capacity : Option Nat) (sc : Searcher.Config := { lineNumber := false }) (std : StandardConfig := {})
    (pats : Array String := #[pat]) (out : Output := {}) : Option ByteArray := do
  let m ← (b.buildMany pats).toOption
  let se : Searcher := sc.build
  let c := Matcher.newCache m
  let r : ScheduleReader := { bytes := input, sched := fun i => sched[i % sched.size]! }
  let lb := match capacity with
    | none => se.config.lineBuffer
    | some k => ({ capacity := k } : LineBuffer.Config).build
  match (se.searchReaderWith m c r ((StandardConfig.build std out).sink m c) lb : Id _) with
  | .ok (s, _, _) => some s.standard.wtr.wtr.bytes
  | .error _ => none

/-- The control's wrong statement: lines matched with their terminator. -/
def wrongLinesB (hir : RegexSyntax.Hir) (t : UInt8) (input : ByteArray) : ByteArray :=
  ((splitLines t input).filter fun l => lineMatchesB hir l).foldl
    (fun out l => out ++ lineWithTerminator t l) .empty

def run : TestM Unit := do
  let mut n := 0
  let mut bad : List String := []
  let mut controlDiffs := 0
  let mut crlfDiffs := 0
  for b in builders do
    for p in patterns do
      let .ok chir := b.config.buildMany #[p] | bad := s!"no HIR for {p}" :: bad
      let hir := chir.searchHir
      let inHyp := noCRLFAnchor hir
      for inp in inputs do
        let expected := printedLinesB hir 10 inp
        let wrong := wrongLinesB hir 10 inp
        let caps : List (Option Nat) := if inp.size ≤ 512 then [none, some 16, some 64] else [none]
        for sc in schedules do
          if inp.size > 1000 && (sc == #[1] || !inHyp) then continue
          for cap in caps do
            match searched b p inp sc cap with
            | none => bad := s!"error: {p} size={inp.size} sched={sc} cap={cap}" :: bad
            | some out =>
              if inHyp then
                n := n + 1
                if out != expected then bad := s!"{p} size={inp.size} sched={sc} cap={cap}" :: bad
                if out != wrong then controlDiffs := controlDiffs + 1
              else if out != expected then crlfDiffs := crlfDiffs + 1
  -- The fields the hypotheses leave free, on the small inputs: BOMs with sniffing off, binary detection
  -- on inputs without the byte, the printer's heading and search separator.
  let rgb : RegexMatcherBuilder := { config := { lineTerminator := some (.byte 10) } }
  let base : Searcher.Config := { lineNumber := false }
  let variants : List (Searcher.Config × StandardConfig × List ByteArray) :=
    [({ base with bomSniffing := false }, {}, bomInputs), ({ base with binary := .quit 0 }, {}, inputs.take 8),
     ({ base with binary := .convert 0 }, {}, inputs.take 8), (base, { heading := true }, inputs.take 8),
     (base, { separatorSearch := some "--".toUTF8 }, inputs.take 8),
     (base, { colors := ColorSpecs.defaultWithColor }, inputs.take 8),
     (base, { perMatchOneLine := true, maxColumnsPreview := true, separatorContext := none,
              separatorFieldContext := "~".toUTF8, separatorPath := some 47, pathTerminator := some 0 }, inputs.take 8)]
  let mut nv := 0
  for (sc, std, ins) in variants do
    for p in ["foo", "x*", "^$", "\\bfoo\\b", "."] do
      let .ok chir := rgb.config.buildMany #[p] | bad := s!"no HIR for {p}" :: bad
      for inp in ins do
        for sched in schedules.take 3 do
          nv := nv + 1
          if searched rgb p inp sched none sc std != some (printedLinesB chir.searchHir 10 inp) then
            bad := s!"variant {p} size={inp.size} sched={sched}" :: bad
  -- Pattern arrays of other shapes, and an output that already holds bytes.
  let shapes : List (Array String) := [#["foo", "bar"], #["x*", "^$"], #["\\bfoo\\b", "é", "a+"], #[]]
  let prefixed : Output := { bytes := "before\n".toUTF8 }
  for b in builders do
    for pats in shapes do
      let .ok chir := b.config.buildMany pats | bad := s!"no HIR for {pats}" :: bad
      if !noCRLFAnchor chir.searchHir then continue
      for inp in inputs.take 8 do
        for (std, out) in [(({} : StandardConfig), ({} : Output)), ({ separatorSearch := some "--".toUTF8 }, prefixed)] do
          nv := nv + 1
          if searched b "" inp #[3, 7, 1] none {lineNumber := false} std pats out !=
              some (out.bytes ++ printedLinesB chir.searchHir 10 inp) then
            bad := s!"shape {pats} size={inp.size}" :: bad
  -- The other hypotheses are needed: a UTF-16 BOM with sniffing on is transcoded, and a matcher whose
  -- line terminator is not the searcher's is refused.
  let mut bomDiffs := 0
  for inp in bomInputs.drop 1 do
    let .ok chir := rgb.config.buildMany #["foo"] | pure ()
    if searched rgb "foo" inp #[1 <<< 30] none != some (printedLinesB chir.searchHir 10 inp) then bomDiffs := bomDiffs + 1
  let nulRefused := (searched { config := { lineTerminator := some (.byte 0) } } "foo" "foo\n".toUTF8 #[1 <<< 30] none).isNone
  check "printed-lines/search = printedLinesB" (bad.isEmpty && n ≥ 9000 && nv ≥ 900)
    s!"{n} comparisons and {nv} variants, mismatches: {bad.take 5}"
  check "printed-lines/control" (controlDiffs ≥ 100) s!"{controlDiffs} differences from the wrong statement"
  check "printed-lines/control/NoCRLFAnchor" (crlfDiffs ≥ 10) s!"{crlfDiffs} differences outside NoCRLFAnchor"
  check "printed-lines/control/bom" (bomDiffs == 3) s!"{bomDiffs} of 3 UTF-16 BOM inputs differ with sniffing on"
  check "printed-lines/control/lineTerminator" nulRefused "a NUL line terminator was not refused"
  IO.println s!"printed-lines: {n} comparisons, {nv} variants, {bad.length} mismatches; controls: {controlDiffs} wrong-statement, {crlfDiffs} CRLF, {bomDiffs} BOM differences"

end Tests.PrintedLines

import CODE.Leangrep.Searcher
import CODE.Leangrep.Printer.Standard
import CODE.Leangrep.GrepRegex.Matcher
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir

/-!
The definitions the planned PRIMARY spec `printed_lines_are_matching_lines` is stated with (PLAN.md
Phase 22, P22.1; DECISIONS.md PR-75, A-89): what plain output is (each line whose content the matcher's
HIR matches, in order, with its terminator), the configurations of a plain line search, and a reader
that may split its input into reads in any way. `lineMatchesB` and `printedLinesB` are the runnable
forms of `LineMatches` and `printedLines`; suite `printed-lines` compares them with the search, and
P22.2 proves them equal.

The block between `BEGIN printedLinesB` and `END printedLinesB` is one text here and in
`Tests/PrintedLines.lean` (the test driver does not import SPEC); `scripts/lint.sh` compares the two.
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

namespace Leangrep.Searcher

/-- The searcher configuration of a plain line search: the terminator `\n`, no context, no
`--invert-match`, `--max-count`, `--passthru` or `--stop-on-nonmatch`, not multi-line, no line
numbers, no heap limit. -/
structure Config.PlainLines (c : Config) : Prop where
  lineTerm : c.lineTerm = .byte 10
  beforeContext : c.beforeContext = 0
  afterContext : c.afterContext = 0
  invertMatch : c.invertMatch = false
  passthru : c.passthru = false
  stopOnNonmatch : c.stopOnNonmatch = false
  maxMatches : c.maxMatches = none
  multiLine : c.multiLine = false
  lineNumber : c.lineNumber = false
  heapLimit : c.heapLimit = none

/-- `bytes` starts with a byte-order mark that the decoder acts on when BOM sniffing is on: UTF-8
(`EF BB BF`, dropped) or UTF-16 (`FF FE`, `FE FF`, transcoded). -/
def StartsWithBom (bytes : ByteArray) : Prop :=
  (bytes.size ≥ 3 ∧ bytes[0]! = 0xEF ∧ bytes[1]! = 0xBB ∧ bytes[2]! = 0xBF) ∨
  (bytes.size ≥ 2 ∧ ((bytes[0]! = 0xFF ∧ bytes[1]! = 0xFE) ∨ (bytes[0]! = 0xFE ∧ bytes[1]! = 0xFF)))

end Leangrep.Searcher

namespace Leangrep.Printer

/-- The standard printer's configuration of plain output: nothing that needs the matches' positions
(`--stats`, `--only-matching`, `--vimgrep`, `--replace`, `--column`), no `--byte-offset`, `--trim` or
`--max-columns`. (Colour is the writer's: an `Output` whose `ansi` is `false` writes none.) -/
structure StandardConfig.PlainLines (c : StandardConfig) : Prop where
  stats : c.stats = false
  onlyMatching : c.onlyMatching = false
  perMatch : c.perMatch = false
  replacement : c.replacement = none
  maxColumns : c.maxColumns = none
  column : c.column = false
  byteOffset : c.byteOffset = false
  trimAscii : c.trimAscii = false

end Leangrep.Printer

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

/-- `hir` has no CRLF-aware line anchor (`^` or `$` under the flag `R`, or every `^` and `$` in the
builder's `crlf` mode). With one, whether rg prints a line depends on the bytes after it: a `$`
between `\r` and `\n` does not hold in the file, but holds at the end of the line searched alone
(session 491: `(?mR)\r$` prints no line that ends in `\r\n`). So "the line matches" is a property of
the line only without them. -/
def NoCRLFAnchor (hir : Hir) : Prop :=
  hir.properties.lookSet.contains .startCRLF = false ∧ hir.properties.lookSet.contains .endCRLF = false

/-- `hir` matches somewhere in `line`, searched as a haystack of its own. -/
def LineMatches (hir : Hir) (line : ByteArray) : Prop :=
  ∃ s e, e ≤ line.size ∧ Matches ({} : LookMatcher) line 0 hir s e

open Classical in
/-- What plain output prints for `input`: each line whose content `hir` matches, in order, with its
terminator (added to a last line that has none). -/
noncomputable def printedLines (hir : Hir) (t : UInt8) (input : ByteArray) : ByteArray :=
  ((Searcher.splitLines t input).filter fun l => decide (LineMatches hir (Searcher.lineContent t l))).foldl
    (fun out l => out ++ Searcher.lineWithTerminator t l) .empty

end Leangrep.GrepRegex

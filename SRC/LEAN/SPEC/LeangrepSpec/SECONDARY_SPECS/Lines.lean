import SPEC.LeangrepSpec.Defs
import CODE.Leangrep
import CODE.Leangrep.AhoCorasick.Ahocorasick
import CODE.Leangrep.AhoCorasick.Automaton
import CODE.Leangrep.AhoCorasick.Dfa
import CODE.Leangrep.AhoCorasick.Nfa.Noncontiguous
import CODE.Leangrep.AhoCorasick.Packed.RabinKarp
import CODE.Leangrep.Core.Search
import CODE.Leangrep.Globset
import CODE.Leangrep.GrepRegex.Config
import CODE.Leangrep.GrepRegex.Literal
import CODE.Leangrep.GrepRegex.Matcher
import CODE.Leangrep.GrepRegex.NonMatching
import CODE.Leangrep.GrepRegex.Strip
import CODE.Leangrep.Ignore.Dir
import CODE.Leangrep.Ignore.Gitignore
import CODE.Leangrep.Memchr
import CODE.Leangrep.Printer.Summary
import CODE.Leangrep.Printer.Util
import CODE.Leangrep.RegexAutomata.Hybrid.Dfa
import CODE.Leangrep.RegexAutomata.Hybrid.Search
import CODE.Leangrep.RegexAutomata.Meta.Regex
import CODE.Leangrep.RegexAutomata.Meta.Strategy
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Builder
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import CODE.Leangrep.RegexAutomata.Util.Alphabet
import CODE.Leangrep.RegexAutomata.Util.Determinize
import CODE.Leangrep.RegexAutomata.Util.Determinize.State
import CODE.Leangrep.RegexAutomata.Util.Look
import CODE.Leangrep.RegexAutomata.Util.Prefilter
import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Hir.Literal
import CODE.Leangrep.RegexSyntax.Utf8
import CODE.Leangrep.Searcher.Core
import CODE.Leangrep.Searcher.Lines
import CODE.Leangrep.Searcher.Sink

/-!
# Lines and the search loop

How leangrep cuts text into lines, and the proofs that its sped-up search loops and output helpers
compute exactly what the plain versions compute.
-/

namespace Leangrep.Searcher.Core

/--SECONDARY SPEC
leangrep's batched line-by-line search gives exactly the same result as the plain one-line-at-a-time
search loop, for a matcher whose candidate-line scan is the standard one and a receiver of results
that follows the rules of a batch-taking receiver, in any well-behaved computation context, on text
whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.fast_line_search_same : Prop :=
  ∀ {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      [Matcher M Caps MErr Cache] [ToString MErr] [Sink S m] (buf : ByteArray) (c : Core M Cache S)
      (hsz : buf.size < USize.size)
      (hscan : ∀ (pos : Nat) (cache : Cache) (r : Core.RunScan), Matcher.scanCandidateLines c.matcher buf pos cache r (Core.runStep buf c.searcher.config.lineTerm.asByte) = Matcher.scanLines (Matcher.findCandidateLineWindow c.matcher buf) buf.size (Core.runStep buf c.searcher.config.lineTerm.asByte) (buf.size + 1) pos cache r)
      (P : S → Prop) (hsink : Sink.TakesRuns S m c.searcher P)
      (hP : Sink.mayQuit (m := m) c.sink c.searcher = false → P c.sink),
    Core.matchByLineFast (m := m) buf c = Core.matchByLineFastLoop buf c

end Leangrep.Searcher.Core

namespace Leangrep.Core.SearchWorker.DrainSink

/--SECONDARY SPEC
The receiver of results that passes output on as it is produced keeps the rules of a batch-taking
receiver whenever the receiver it wraps keeps them and has no output waiting.
-/
def _root_.LeangrepSpec.drain_sink_takes_runs : Prop :=
  ∀ {S : Type} [Searcher.Sink S IO] (se : Searcher) (P : S → Prop)
      (h : Searcher.Sink.TakesRuns S IO se P) (take : S → ByteArray × S)
      (write : ByteArray → IO Unit) (htake : ∀ s, P s → take s = (ByteArray.empty, s)),
    Searcher.Sink.TakesRuns (DrainSink S) IO se (fun d => P d.inner ∧ d.take = take ∧ d.write = write)

end Leangrep.Core.SearchWorker.DrainSink

namespace Leangrep.Core.SearchWorker

/--SECONDARY SPEC
Taking the pending output of a summary receiver that has none gives nothing and leaves the receiver
unchanged.
-/
def _root_.LeangrepSpec.summary_take_empty : Prop :=
  ∀ {M Cache : Type} (s : Printer.SummarySink M Cache)
      (h : s.summary.wtr.wtr.bytes = ByteArray.empty),
    (let (bytes, summary) := s.summary.takeOutput
     (bytes, { s with summary })) = (ByteArray.empty, s)

end Leangrep.Core.SearchWorker

namespace Leangrep.Printer.SummarySink
open Leangrep.Searcher

/--SECONDARY SPEC
The summary receiver (as used by -c, -l and the like) keeps the rules of a batch-taking receiver
while it is not set to stop at the first match, provided the matcher never reports an error.
-/
def _root_.LeangrepSpec.summary_sink_takes_runs : Prop :=
  ∀ {M Caps MErr Cache : Type} [Matcher M Caps MErr Cache] [ToString MErr] {m : Type → Type}
      [Monad m] [LawfulMonad m] [MonadClock m] (hne : MErr → False) (se : Searcher) (sm : Summary),
    Sink.TakesRuns (SummarySink M Cache) m se
      (fun s => (s.stats.isNone && s.summary.config.kind.quitEarly) = false ∧ s.summary = sm)

end Leangrep.Printer.SummarySink

namespace Leangrep.Printer
open Leangrep.Matcher (LineTerminator)

/--SECONDARY SPEC
leangrep's check of whether a range of the buffer ends with the line terminator gives the same
answer as checking the copied range.
-/
def _root_.LeangrepSpec.suffix_range_check_same : Prop :=
  ∀ (lineTerm : LineTerminator) (buf : ByteArray) (start stop : Nat),
    isSuffixRange lineTerm buf start stop = lineTerm.isSuffix (buf.extract start stop)

end Leangrep.Printer

namespace Leangrep.Searcher.LineStep
open Leangrep.Matcher

/--SECONDARY SPEC
Stepping through a block of text line by line, leangrep reports no further line exactly when it has
reached the end of the range; otherwise it reports the line that starts where it stands (ending just
after the next line terminator, or at the end of the range) and moves to that line's end.
-/
def _root_.LeangrepSpec.line_stepper_correct : Prop :=
  ∀ (st : LineStep) (bytes : ByteArray) (h : st.end ≤ bytes.size) (hsz : bytes.size < USize.size),
    (st.next bytes = none ↔ st.end ≤ st.pos) ∧
    (∀ s e st', st.next bytes = some ((s, e), st') →
      s = st.pos ∧ IsLine st.lineTerm bytes st.end s e ∧ st' = { st with pos := e })

end Leangrep.Searcher.LineStep

namespace Leangrep.Searcher
open Leangrep.Matcher

/--SECONDARY SPEC
For any position inside a block of text, leangrep finds the line that contains it: the line starts
at the beginning of the text or just after a line terminator, and ends just after the next line
terminator or at the end of the text.
-/
def _root_.LeangrepSpec.locate_line_correct : Prop :=
  ∀ (bytes : ByteArray) (t : UInt8) (i : Nat) (hi : i < bytes.size) (hsz : bytes.size < USize.size),
    let l := Lines.locate bytes t (Match.zero i)
    l.start ≤ i ∧ i < l.end ∧ IsLine t bytes bytes.size l.start l.end ∧
      (l.start = 0 ∨ bytes[l.start - 1]! = t)

end Leangrep.Searcher

namespace Leangrep.Searcher.Core

/--SECONDARY SPEC
When the search runs with real input and output, leangrep's batched line-by-line search gives
exactly the same result as the plain one-line-at-a-time search loop, for a matcher whose
candidate-line scan is the standard one and a receiver of results that follows the rules of a
batch-taking receiver, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.fast_line_search_same_io : Prop :=
  ∀ {M Caps MErr Cache S : Type} [Matcher M Caps MErr Cache] [ToString MErr] [Sink S IO]
      (buf : ByteArray) (c : Core M Cache S) (hsz : buf.size < USize.size)
      (hscan : ∀ (pos : Nat) (cache : Cache) (r : Core.RunScan), Matcher.scanCandidateLines c.matcher buf pos cache r (Core.runStep buf c.searcher.config.lineTerm.asByte) = Matcher.scanLines (Matcher.findCandidateLineWindow c.matcher buf) buf.size (Core.runStep buf c.searcher.config.lineTerm.asByte) (buf.size + 1) pos cache r)
      (P : S → Prop) (hsink : Sink.TakesRuns S IO c.searcher P)
      (hP : Sink.mayQuit (m := IO) c.sink c.searcher = false → P c.sink),
    Core.matchByLineFast (m := IO) buf c = Core.matchByLineFastLoop buf c

end Leangrep.Searcher.Core

namespace Leangrep.Core.SearchWorker

/--SECONDARY SPEC
Searching a file by its path through leangrep's search worker does exactly what the searcher's own
file search does. The worker's search is defined as the searcher's, so this holds by definition.
-/
def _root_.LeangrepSpec.search_path_same : Prop :=
  ∀ (searcher : Searcher) (matcher : PatternMatcher) (path : String) {S : Type} [Searcher.Sink S IO]
      (sink : S) (cache : PatternCache) (lineBuffer : Searcher.LineBuffer),
    searchPathOn searcher matcher path sink cache lineBuffer =
      searcher.searchPath matcher cache path sink lineBuffer

end Leangrep.Core.SearchWorker

namespace Leangrep.Core.SearchWorker

/--SECONDARY SPEC
Searching standard input through leangrep's search worker does exactly what the searcher's own
reader search does on standard input. The worker's search is defined as the searcher's, so this
holds by definition.
-/
def _root_.LeangrepSpec.search_stdin_same : Prop :=
  ∀ (searcher : Searcher) (matcher : PatternMatcher) {S : Type} [Searcher.Sink S IO] (sink : S)
      (cache : PatternCache) (lineBuffer : Searcher.LineBuffer),
    searchStdinOn searcher matcher sink cache lineBuffer =
      searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer

end Leangrep.Core.SearchWorker

namespace Leangrep.Core.SearchWorker

/--SECONDARY SPEC
For leangrep's own pattern matcher with a summary receiver (as used by -c, -l and the like), the
batched line-by-line search gives exactly the same result as the plain search loop, on text whose
size fits the computer's address range.
-/
def _root_.LeangrepSpec.fast_line_search_same_summary : Prop :=
  ∀ {m : Type → Type} [Monad m] [LawfulMonad m] [Printer.MonadClock m] (buf : ByteArray)
      (c : Searcher.Core GrepRegex.RegexMatcher GrepRegex.RegexCache (Printer.SummarySink GrepRegex.RegexMatcher GrepRegex.RegexCache))
      (hsz : buf.size < USize.size),
    Searcher.Core.matchByLineFast (m := m) buf c = Searcher.Core.matchByLineFastLoop buf c

end Leangrep.Core.SearchWorker

namespace Leangrep.Core.SearchWorker

/--SECONDARY SPEC
For leangrep's own pattern matcher with a summary receiver whose output is passed on as it is
produced, starting with no pending output, the batched line-by-line search gives exactly the same
result as the plain search loop, on text whose size fits the computer's address range.
-/
def _root_.LeangrepSpec.fast_line_search_same_drain : Prop :=
  ∀ (buf : ByteArray)
      (c : Searcher.Core PatternMatcher PatternCache (DrainSink (Printer.SummarySink PatternMatcher PatternCache)))
      (hsz : buf.size < USize.size) (htake : c.sink.take = summaryTake)
      (hempty : c.sink.inner.summary.wtr.wtr.bytes = ByteArray.empty),
    Searcher.Core.matchByLineFast (m := IO) buf c = Searcher.Core.matchByLineFastLoop buf c

end Leangrep.Core.SearchWorker

namespace Leangrep.Printer
open Leangrep.Matcher (Match)

/--SECONDARY SPEC
When leangrep removes the line terminator from a line, it returns the terminator and the line
without it: if the line ends with the terminator, it splits it off (together with the carriage
return before it, when the terminator is CRLF); otherwise it leaves the line as it is and returns no
terminator.
-/
def _root_.LeangrepSpec.trim_line_terminator_same : Prop :=
  ∀ (searcher : Searcher) (buf : ByteArray) (line : Match),
    trimLineTerminator searcher buf line =
      (if searcher.lineTerminator.isSuffix (buf.extract line.start line.end) then
        let e := line.end - 1
        let e := if searcher.lineTerminator.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8
          then e - 1 else e
        (buf.extract e line.end, line.withEnd e)
      else (.empty, line))

end Leangrep.Printer

namespace Leangrep.GrepRegex.RegexMatcher

/--SECONDARY SPEC
The batched candidate-line scan leangrep's searcher runs with its regex matcher (with the lazy-DFA and
literal fast paths that keep their search state from one line to the next) gives exactly the answers,
working memory included, of looking for candidate lines one at a time with the matcher's own
candidate-line search (the one candidate_line_search_correct describes), for every matcher, text,
starting position and working memory.
-/
def _root_.LeangrepSpec.scan_candidate_lines_same : Prop :=
  ∀ (m : RegexMatcher) (hay : ByteArray) (start : Nat) (cache : RegexCache) {σ : Type} (s : σ)
      (step : σ → Nat → σ × Option Nat),
    Matcher.scanCandidateLines m hay start cache s step =
      Matcher.scanLines (Matcher.findCandidateLineWindow m hay) hay.size step (hay.size + 1) start cache s

end Leangrep.GrepRegex.RegexMatcher

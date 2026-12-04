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

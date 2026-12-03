import CODE.Leangrep.Core.Search
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.GrepRegex.Literal
import SPEC.LeangrepSpec.Defs.GrepRegex.Matcher
import SPEC.LeangrepSpec.Defs.Memchr
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Literal
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Regex
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Strategy
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa
import SPEC.LeangrepSpec.Defs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8
import SPEC.LeangrepSpec.Defs.Searcher.Lines
import SPEC.LeangrepSpec.Defs.Searcher.Sink

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/Core/Search.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.Core.SearchWorker
/-- The summary sink's `take` of `SearchWorker.searchWith`. -/
def summaryTake (sink : Printer.SummarySink PatternMatcher PatternCache) :
    ByteArray × Printer.SummarySink PatternMatcher PatternCache :=
  let (bytes, summary) := sink.summary.takeOutput
  (bytes, { sink with summary })

end Leangrep.Core.SearchWorker

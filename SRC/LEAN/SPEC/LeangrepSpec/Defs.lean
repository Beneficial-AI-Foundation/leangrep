import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.Core.Search
import SPEC.LeangrepSpec.Defs.Globset
import SPEC.LeangrepSpec.Defs.Globset.Glob
import SPEC.LeangrepSpec.Defs.GrepRegex.Config
import SPEC.LeangrepSpec.Defs.GrepRegex.Literal
import SPEC.LeangrepSpec.Defs.GrepRegex.Matcher
import SPEC.LeangrepSpec.Defs.Ignore.Dir
import SPEC.LeangrepSpec.Defs.Ignore.Gitignore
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
import SPEC.LeangrepSpec.Defs.Searcher.Printed
import SPEC.LeangrepSpec.Defs.Searcher.Sink

/-! The definitions the specs are stated with (see each module). -/

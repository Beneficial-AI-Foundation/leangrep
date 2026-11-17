import Tests.Harness
import Tests.Bstr
import Tests.SyntaxTypes
import Tests.AutomataTypes
import Tests.MatcherTypes
import Tests.SearcherTypes
import Tests.Memchr
import Tests.RegexSuite

/-- Every test suite, by name. Add new suites here.
`lake test` runs all; `lake test -- regex` runs those whose name starts with "regex". -/
def suites : List (String × Tests.TestM Unit) := [
  ("memchr", Tests.Memchr.run),
  ("bstr", Tests.Bstr.run),
  ("syntax-types", Tests.SyntaxTypes.run),
  ("automata-types", Tests.AutomataTypes.run),
  ("matcher-types", Tests.MatcherTypes.run),
  ("searcher-types", Tests.SearcherTypes.run),
  ("regex", Tests.RegexSuite.run)
]

def main (args : List String) : IO UInt32 :=
  Tests.runSuites suites args

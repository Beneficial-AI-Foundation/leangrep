import Tests.Harness
import Tests.Bstr
import Tests.SyntaxTypes
import Tests.SyntaxGolden
import Tests.SyntaxInterval
import Tests.SyntaxUnicode
import Tests.AutomataTypes
import Tests.MatcherTypes
import Tests.SearcherTypes
import Tests.IgnoreTypes
import Tests.Memchr
import Tests.RegexSuite

/-- Every test suite, by name. Add new suites here.
`lake test` runs all; `lake test -- regex` runs those whose name starts with "regex". -/
def suites : List (String × Tests.TestM Unit) := [
  ("memchr", Tests.Memchr.run),
  ("bstr", Tests.Bstr.run),
  ("syntax-types", Tests.SyntaxTypes.run),
  ("syntax-ast", Tests.SyntaxGolden.runAst),
  ("syntax-hir", Tests.SyntaxGolden.runHir),
  ("syntax-interval", Tests.SyntaxInterval.run),
  ("syntax-unicode", Tests.SyntaxUnicode.run),
  ("automata-types", Tests.AutomataTypes.run),
  ("matcher-types", Tests.MatcherTypes.run),
  ("searcher-types", Tests.SearcherTypes.run),
  ("ignore-types", Tests.IgnoreTypes.run),
  ("regex", Tests.RegexSuite.run)
]

def main (args : List String) : IO UInt32 :=
  Tests.runSuites suites args

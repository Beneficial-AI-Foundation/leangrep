import Tests.Harness
import Tests.Bstr
import Tests.Memchr
import Tests.RegexSuite

/-- Every test suite, by name. Add new suites here.
`lake test` runs all; `lake test -- regex` runs those whose name starts with "regex". -/
def suites : List (String × Tests.TestM Unit) := [
  ("memchr", Tests.Memchr.run),
  ("bstr", Tests.Bstr.run),
  ("regex", Tests.RegexSuite.run)
]

def main (args : List String) : IO UInt32 :=
  Tests.runSuites suites args

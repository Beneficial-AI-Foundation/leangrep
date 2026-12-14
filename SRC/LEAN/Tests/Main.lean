import Tests.Harness
import Tests.HybridFwdRO
import Tests.ScanLines
import Tests.SinkRuns
import Tests.SearcherRound
import Tests.Bstr
import Tests.BstrGrapheme
import Tests.SyntaxTypes
import Tests.SyntaxGolden
import Tests.SyntaxInterval
import Tests.SyntaxUnicode
import Tests.SyntaxHirBuild
import Tests.SyntaxUtf8
import Tests.SyntaxLiteral
import Tests.AutomataTypes
import Tests.AutomataLook
import Tests.AutomataCaptures
import Tests.AutomataNfa
import Tests.AutomataMeta
import Tests.AutomataPrefilter
import Tests.AutomataAlphabet
import Tests.AutomataDfa
import Tests.AutomataDeterminize
import Tests.AutomataHybrid
import Tests.AutomataHybridSearch
import Tests.AutomataHybridRegex
import Tests.MatcherTypes
import Tests.Matcher
import Tests.GrepRegex
import Tests.SearcherTypes
import Tests.SearcherLines
import Tests.SearcherUtil
import Tests.SearcherGlue
import Tests.SearcherLineBuffer
import Tests.SearcherMod
import Tests.SearcherCache
import Tests.SearchWorker
import Tests.SearchWorkerLazy
import Tests.PrinterUtil
import Tests.PrinterStandard
import Tests.PrinterSummary
import Tests.PrinterJson
import Tests.PrinterColor
import Tests.Glob
import Tests.IgnoreTypes
import Tests.Gitignore
import Tests.IgnoreDir
import Tests.Walk
import Tests.Walkdir
import Tests.CliEscape
import Tests.CliHuman
import Tests.Lexopt
import Tests.Flags
import Tests.HiArgs
import Tests.Memchr
import Tests.RegexSuite
import Tests.RegexSpec
import Tests.PrintedLines
import Tests.FlagsConfig
import Tests.FlagsParse
import Tests.CliPattern
import Tests.EncodingRs
import Tests.EncodingRsIo
import Tests.Os
import Tests.AhoCorasick
import Tests.Teddy

/-- Every test suite, by name. Add new suites here.
`lake test` runs all; `lake test -- regex` runs those whose name starts with "regex". -/
def suites : List (String × Tests.TestM Unit) := [
  ("memchr", Tests.Memchr.run),
  ("bstr", Tests.Bstr.run),
  ("bstr-grapheme", Tests.BstrGrapheme.run),
  ("syntax-types", Tests.SyntaxTypes.run),
  ("syntax-ast", Tests.SyntaxGolden.runAst),
  ("syntax-hir", Tests.SyntaxGolden.runHir),
  ("syntax-interval", Tests.SyntaxInterval.run),
  ("syntax-unicode", Tests.SyntaxUnicode.run),
  ("syntax-hir-build", Tests.SyntaxHirBuild.run),
  ("syntax-utf8", Tests.SyntaxUtf8.run),
  ("syntax-literal", Tests.SyntaxLiteral.run),
  ("automata-types", Tests.AutomataTypes.run),
  ("automata-look", Tests.AutomataLook.run),
  ("automata-captures", Tests.AutomataCaptures.run),
  ("automata-nfa", Tests.AutomataNfa.run),
  ("automata-meta", Tests.AutomataMeta.run),
  ("automata-prefilter", Tests.AutomataPrefilter.run),
  ("automata-alphabet", Tests.AutomataAlphabet.run),
  ("automata-dfa", Tests.AutomataDfa.run),
  ("automata-determinize", Tests.AutomataDeterminize.run),
  ("automata-hybrid", Tests.AutomataHybrid.run),
  ("automata-hybrid-search", Tests.AutomataHybridSearch.run),
  ("automata-hybrid-regex", Tests.AutomataHybridRegex.run),
  ("matcher-types", Tests.MatcherTypes.run),
  ("matcher", Tests.Matcher.run),
  ("grep-regex", Tests.GrepRegex.run),
  ("searcher-types", Tests.SearcherTypes.run),
  ("searcher-lines", Tests.SearcherLines.run),
  ("searcher-util", Tests.SearcherUtil.run),
  ("searcher-glue", Tests.SearcherGlue.run),
  ("searcher-linebuffer", Tests.SearcherLineBuffer.run),
  ("searcher-mod", Tests.SearcherMod.run),
  ("searcher-cache", Tests.SearcherCache.run),
  ("search-worker", do Tests.SearchWorker.run; Tests.SearchWorkerLazy.runAll),
  ("printer-util", Tests.PrinterUtil.run),
  ("printer-standard", Tests.PrinterStandard.run),
  ("printer-summary", Tests.PrinterSummary.run),
  ("printer-json", Tests.PrinterJson.run),
  ("printer-color", Tests.PrinterColor.run),
  ("glob", Tests.Glob.run),
  ("gitignore", Tests.Gitignore.run),
  ("ignore-types", Tests.IgnoreTypes.run),
  ("ignore-dir", Tests.IgnoreDir.run),
  ("walk", Tests.Walk.run),
  ("walkdir", Tests.Walkdir.run),
  ("cli-escape", Tests.CliEscape.run),
  ("cli-human", Tests.CliHuman.run),
  ("lexopt", Tests.Lexopt.run),
  ("flags", Tests.Flags.run),
  ("flags-hiargs", Tests.HiArgs.run),
  ("flags-config", Tests.FlagsConfig.run),
  ("flags-parse", Tests.FlagsParse.run),
  ("regex", Tests.RegexSuite.run),
  ("regex-spec", Tests.RegexSpec.run),
  ("printed-lines", Tests.PrintedLines.run),
  ("cli-pattern", Tests.CliPattern.run),
  ("encoding-rs", Tests.EncodingRs.run),
  ("encoding-rs-io", Tests.EncodingRsIo.run),
  ("os", Tests.Os.run),
  ("aho-corasick", Tests.AhoCorasick.run),
  ("teddy", Tests.Teddy.run),
  ("hybrid-fwd-ro", Tests.HybridFwdRO.run),
  ("scan-lines", Tests.ScanLines.run),
  ("sink-runs", Tests.SinkRuns.run),
  ("searcher-round", Tests.SearcherRound.run)
]

/-- A panic in pure code only prints `PANIC` and returns a default value, so a test that
reaches one could still pass. With `LEAN_ABORT_ON_PANIC` set the runtime aborts instead (exit
code 134), and Lake cannot set a variable for the test driver, so the driver runs itself again
with it set. -/
def main (args : List String) : IO UInt32 := do
  -- `flags-parse`'s `test_stdin_log_line`: log `is_readable_stdin` for the stdin it was given.
  if (← IO.getEnv "LEANGREP_TEST_STDIN_LOG").isSome then
    Leangrep.Core.Logger.init
    Leangrep.Log.setMaxLevel .debug
    discard Leangrep.Cli.isReadableStdin
    return 0
  if (← IO.getEnv "LEAN_ABORT_ON_PANIC").isSome then
    return ← Tests.runSuites suites args
  let self ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := self.toString, args := args.toArray, env := #[("LEAN_ABORT_ON_PANIC", some "1")] }
  child.wait

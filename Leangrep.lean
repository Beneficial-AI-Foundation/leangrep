import Leangrep.Memchr
import Leangrep.Bstr.Utf8
import Leangrep.Bstr.ByteSlice
import Leangrep.Bstr.Escape
import Leangrep.RegexSyntax.Ast
import Leangrep.RegexSyntax.Hir
import Leangrep.RegexSyntax.Error
import Leangrep.RegexSyntax.Api
import Leangrep.RegexSyntax.UnicodeTables
import Leangrep.RegexSyntax.Unicode
import Leangrep.RegexSyntax.Ast.Parse
import Leangrep.RegexSyntax.Ast.Print
import Leangrep.RegexSyntax.Hir.Print
import Leangrep.RegexSyntax.Hir.Translate
import Leangrep.RegexSyntax.Parser
import Leangrep.RegexSyntax
import Leangrep.RegexSyntax.Utf8
import Leangrep.RegexAutomata.Util.Primitives
import Leangrep.RegexAutomata.Util.Utf8
import Leangrep.RegexAutomata.Util.Search
import Leangrep.RegexAutomata.Util.Look
import Leangrep.RegexAutomata.Util.Captures
import Leangrep.RegexAutomata.Util.SparseSet
import Leangrep.RegexAutomata.Util.Empty
import Leangrep.RegexAutomata.Util.Iter
import Leangrep.RegexAutomata.Nfa.Thompson.Error
import Leangrep.RegexAutomata.Nfa.Thompson.Nfa
import Leangrep.RegexAutomata.Nfa.Thompson.Builder
import Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import Leangrep.RegexAutomata.Nfa.Thompson.Map
import Leangrep.RegexAutomata.Nfa.Thompson.Compiler
import Leangrep.RegexAutomata.Nfa.Thompson.PikeVM
import Leangrep.RegexAutomata.Api
import Leangrep.RegexAutomata.Util.Syntax
import Leangrep.RegexAutomata.Meta.Error
import Leangrep.RegexAutomata.Meta.Strategy
import Leangrep.RegexAutomata.Meta.Regex
import Leangrep.RegexAutomata
import Leangrep.Matcher
import Leangrep.Matcher.Interpolate
import Leangrep.GrepRegex.Api
import Leangrep.GrepRegex.Error
import Leangrep.GrepRegex.Ast
import Leangrep.GrepRegex.Strip
import Leangrep.GrepRegex.Ban
import Leangrep.GrepRegex.NonMatching
import Leangrep.GrepRegex.Config
import Leangrep.GrepRegex.Matcher
import Leangrep.GrepRegex
import Leangrep.Searcher.Searcher
import Leangrep.Searcher.Lines
import Leangrep.Searcher.Sink
import Leangrep.Searcher.Api
import Leangrep.Searcher.LineBuffer
import Leangrep.Searcher.Core
import Leangrep.Searcher.Glue
import Leangrep.Searcher
import Leangrep.Searcher.IO
import Leangrep.Printer.Api
import Leangrep.Printer.Util
import Leangrep.Printer.Counter
import Leangrep.Printer.Path
import Leangrep.Printer.Standard
import Leangrep.Printer.Summary
import Leangrep.Printer
import Leangrep.Globset.Api
import Leangrep.Globset.Glob
import Leangrep.Ignore
import Leangrep.Ignore.Api
import Leangrep.Ignore.IO.Api

/-!
Root of the `Leangrep` library: a port of ripgrep to Lean 4.

Import every finished module here so `lake build` checks it. The module layout
mirrors ripgrep's crates; see CLAUDE.md and PORT_MAP.md.
-/

import PROOF.LeangrepProofs.Basic
import PROOF.LeangrepProofs.AhoCorasick.Ahocorasick
import PROOF.LeangrepProofs.AhoCorasick.Automaton
import PROOF.LeangrepProofs.AhoCorasick.Dfa
import PROOF.LeangrepProofs.AhoCorasick.Nfa.Noncontiguous
import PROOF.LeangrepProofs.AhoCorasick.Packed.RabinKarp
import PROOF.LeangrepProofs.BitMask
import PROOF.LeangrepProofs.Core.Search
import PROOF.LeangrepProofs.Globset
import PROOF.LeangrepProofs.Globset.Glob
import PROOF.LeangrepProofs.GrepRegex.Build
import PROOF.LeangrepProofs.GrepRegex.Bytes
import PROOF.LeangrepProofs.GrepRegex.Config
import PROOF.LeangrepProofs.GrepRegex.HirBytes
import PROOF.LeangrepProofs.GrepRegex.HirBytesCtor
import PROOF.LeangrepProofs.GrepRegex.Literal
import PROOF.LeangrepProofs.GrepRegex.LiteralBytes
import PROOF.LeangrepProofs.GrepRegex.Matcher
import PROOF.LeangrepProofs.GrepRegex.NonMatching
import PROOF.LeangrepProofs.GrepRegex.ScanLines
import PROOF.LeangrepProofs.GrepRegex.FoldMatches
import PROOF.LeangrepProofs.GrepRegex.PrefilterCut
import PROOF.LeangrepProofs.GrepRegex.Strip
import PROOF.LeangrepProofs.Ignore.Dir
import PROOF.LeangrepProofs.Ignore.Gitignore
import PROOF.LeangrepProofs.Memchr
import PROOF.LeangrepProofs.Printer.Summary
import PROOF.LeangrepProofs.Printer.Standard
import PROOF.LeangrepProofs.Printer.Util
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Dfa
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.Search
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchEnd
import PROOF.LeangrepProofs.RegexAutomata.Hybrid.SearchRO
import PROOF.LeangrepProofs.RegexAutomata.Meta.Literal
import PROOF.LeangrepProofs.RegexAutomata.Meta.Regex
import PROOF.LeangrepProofs.RegexAutomata.Meta.Strategy
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.LiteralTrie
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM
import PROOF.LeangrepProofs.RegexAutomata.Util.Alphabet
import PROOF.LeangrepProofs.RegexAutomata.Util.Determinize
import PROOF.LeangrepProofs.RegexAutomata.Util.Prefilter
import PROOF.LeangrepProofs.RegexSyntax.Hir
import PROOF.LeangrepProofs.RegexSyntax.Hir.Interval
import PROOF.LeangrepProofs.RegexSyntax.Hir.Literal
import PROOF.LeangrepProofs.RegexSyntax.Utf8
import PROOF.LeangrepProofs.Searcher.Core
import PROOF.LeangrepProofs.Searcher.Lines
import PROOF.LeangrepProofs.Searcher.Sink
import PROOF.LeangrepProofs.Totality
import PROOF.LeangrepProofs.Specs.ByteSearch
import PROOF.LeangrepProofs.Specs.Globs
import PROOF.LeangrepProofs.Specs.IgnoreRules
import PROOF.LeangrepProofs.Specs.LineMatching
import PROOF.LeangrepProofs.Specs.Lines
import PROOF.LeangrepProofs.Specs.LiteralShortcuts
import PROOF.LeangrepProofs.Specs.RegexEngine
import PROOF.LeangrepProofs.Specs.RegexMeaning

/-!
# LeangrepProofs

Proofs about the port (PLAN.md Phase 13, DECISIONS.md D-020). Nothing imports this library:
`leangrep` and the tests are built without it, so a proof never changes the binary. It is a
default Lake target, so `lake build` checks every proof.

The rules of PLAN.md Phase 13, in short:

* A task prints its statements and specifications; they are pasted as printed. Helper lemmas are
  free. A false statement stops the task (counterexample in PROGRESS.md and DECISIONS.md part 3).
* No unfinished proof and no added assumption or compiled-code trick is committed;
  `scripts/lint.sh` lists the words it refuses.
* Each theorem a task's "done when" line names has an axiom guard right after it
  (`#print axioms`; `scripts/axioms.py` fails unless it prints only `propext`, `Classical.choice`
  and `Quot.sound`)
  (until P13.21, session 194, `LeangrepProofs/BitMask.lean` also had per-lemma axioms; it is now proved by hand).
* A theorem that stops compiling is a failing test: repair the proof or undo the change. Never
  delete or weaken a theorem.
* Lean core only; no new dependency.

Every proof module is imported here.
-/

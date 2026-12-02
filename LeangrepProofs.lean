import LeangrepProofs.Basic
import LeangrepProofs.AhoCorasick.Ahocorasick
import LeangrepProofs.AhoCorasick.Automaton
import LeangrepProofs.AhoCorasick.Dfa
import LeangrepProofs.AhoCorasick.Nfa.Noncontiguous
import LeangrepProofs.AhoCorasick.Packed.RabinKarp
import LeangrepProofs.BitMask
import LeangrepProofs.Core.Search
import LeangrepProofs.Globset
import LeangrepProofs.Globset.Glob
import LeangrepProofs.GrepRegex.Build
import LeangrepProofs.GrepRegex.Bytes
import LeangrepProofs.GrepRegex.Config
import LeangrepProofs.GrepRegex.HirBytes
import LeangrepProofs.GrepRegex.HirBytesCtor
import LeangrepProofs.GrepRegex.Literal
import LeangrepProofs.GrepRegex.LiteralBytes
import LeangrepProofs.GrepRegex.Matcher
import LeangrepProofs.GrepRegex.NonMatching
import LeangrepProofs.GrepRegex.ScanLines
import LeangrepProofs.GrepRegex.Strip
import LeangrepProofs.Ignore.Dir
import LeangrepProofs.Ignore.Gitignore
import LeangrepProofs.Memchr
import LeangrepProofs.Printer.Summary
import LeangrepProofs.Printer.Util
import LeangrepProofs.RegexAutomata.Hybrid.Dfa
import LeangrepProofs.RegexAutomata.Hybrid.Search
import LeangrepProofs.RegexAutomata.Hybrid.SearchRO
import LeangrepProofs.RegexAutomata.Meta.Literal
import LeangrepProofs.RegexAutomata.Meta.Regex
import LeangrepProofs.RegexAutomata.Meta.Strategy
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Builder
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import LeangrepProofs.RegexAutomata.Nfa.Thompson.LiteralTrie
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa
import LeangrepProofs.RegexAutomata.Nfa.Thompson.PikeVM
import LeangrepProofs.RegexAutomata.Util.Alphabet
import LeangrepProofs.RegexAutomata.Util.Determinize
import LeangrepProofs.RegexAutomata.Util.Prefilter
import LeangrepProofs.RegexSyntax.Hir
import LeangrepProofs.RegexSyntax.Hir.Interval
import LeangrepProofs.RegexSyntax.Hir.Literal
import LeangrepProofs.RegexSyntax.Utf8
import LeangrepProofs.Searcher.Core
import LeangrepProofs.Searcher.Lines
import LeangrepProofs.Searcher.Sink
import LeangrepProofs.Totality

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
  (`#guard_msgs in #print axioms`), with only `propext`, `Classical.choice` and `Quot.sound`
  (until P13.21, session 194, `LeangrepProofs/BitMask.lean` also had per-lemma axioms; it is now proved by hand).
* A theorem that stops compiling is a failing test: repair the proof or undo the change. Never
  delete or weaken a theorem.
* Lean core only; no new dependency.

Every proof module is imported here.
-/

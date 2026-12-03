# Stability

**Proved here:** nothing yet as a spec of its own. Two related facts are proved inside the
Correctness specs: the matcher's line searches never fail with an error
(`candidate_line_search_correct`, `line_match_check_correct`), and the working memory of each search
engine stays valid across searches (`pikevm_search_correct`, `lazy_dfa_forward_search_correct`).

**Wanted, not proved (open obligations):**
- *leangrep never crashes.* Not proved. Every `panic!` and `unreachable!` in the port is marked as a
  real invariant (`SRC/scripts/lint.sh`), but none of those invariants is proved, and an
  out-of-range array access in Lean returns a default value rather than failing, which no theorem
  rules out either.
- *leangrep never hangs.* PLAN.md Phase 19 made every function total that could be (the build
  checks each one still unfolds: `PROOF/LeangrepProofs/Totality.lean`), but five `partial def`s
  remain (`SRC/scripts/partial-allowed.txt`: they read input of unbounded length), and the termination
  of a whole search is not a theorem.
- *Memory use is bounded.* Not proved. The lazy DFA's cache and the search buffers have size limits in
  the code; no theorem bounds them.

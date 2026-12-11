# Correctness

**Proved here** (one file per topic; `specs.csv` has the plain-language list, and
`SRC/LEAN/SPEC/DEPENDENCIES.md` shows which specs the others are built on). A PRIMARY spec is a
property of one of leangrep's big abstractions that a person weighing leangrep against another grep
would check (DECISIONS.md A-87):

- **Line matching** (`LineMatching.lean`, 3 specs): the matcher is built from the parsed form of your
  patterns, and its line searches find exactly the lines that parsed form matches, never failing with
  an error and never skipping a matching line (the closing theorems of PLAN.md Phase 20), including
  the batched scan the searcher runs (`scan_candidate_lines_same`, A-88).
- **Regex engine** (`RegexEngine.lean`, 1 spec): the regex engine's yes/no check (`is_match`) answers
  exactly as the mathematical meaning of the parsed patterns says, through every engine behind it (the
  lazy DFA and the PikeVM). leangrep runs it on glob regexes; the line search uses the half search of
  `line_match_check_correct`. A search's text is the haystack up to its end (`Input.haystackEnd`, the haystack's
  size unless a caller sets it: A-80); the definitions in `SPEC/LeangrepSpec/Defs/` read that text
  (`Input.logical`).
- **Globs** (`Globs.lean`, 1 spec): the set of globs behind `--glob`, `--type` and ignore files
  reports exactly the globs that match a path.
- **Ignore rules** (`IgnoreRules.lean`, 2 specs): in a `.gitignore` file the last rule whose glob
  matches decides; how overrides, ignore files and file types combine.

There are 7 PRIMARY specs here and 64 SECONDARY specs in `SPEC/LeangrepSpec/SECONDARY_SPECS/`: the
engines and the facts the PRIMARY specs are built on (the NFA compiler, the PikeVM, the lazy DFA,
the prefilters, literal extraction, the byte searches), equalities between a fast and a plain version
(the batched line search, the lazy DFA's inner loop), and helpers. A few of them say less than their
names suggest: `search_path_same` and `search_stdin_same` hold by definition;
`runnable_regex_semantics_agrees` and `runnable_glob_semantics_agrees` relate two definitions of the
spec (the executable one is what the test suites compare with Rust's answers), not the program;
`memrchr2_finds_last` and `memrchr3_finds_last` are about functions only the dense DFA's backward
search calls, which leangrep does not run. The specs are headline theorems of the proof library
(PLAN.md Phases 13, 18, 20 and 21). The proof library has about 3,600 more theorems; they are
helpers of these and stay in `PROOF/` without a spec of their own.

**Assumptions that are tested, not proved.** Some specs carry one of these as an explicit
hypothesis, and their English says so:
- `TranslatesWFOn`: the translator turns the patterns at hand into a well-formed HIR (suite
  `regex-spec`). Not true of every pattern: a negated class whose ranges meet at the surrogate gap
  (`[^\x{D7FF}\x{E000}]`) translates, as in Rust, to a class that is not canonical, so the earlier
  global hypothesis `TranslatesWF` was false and the specs that assumed it held vacuously (A-88).
  Such patterns are outside `matcher_built_from_patterns`.
- `TwoWayAgrees` (and the local `hTW`): memchr's Two-Way substring search agrees with the naive search
  on the finders it builds (suites `memchr`, `automata-prefilter`).
- `RegexAgrees`: a glob's regular expression, run by the regex engine, decides what the glob matches
  (suite `glob`, `SRC/scripts/difftest.sh`).
- *The C behind `@[extern]`:* `Memchr.memchr` and `memrchr` run as libc's (`c/leangrep_memchr.c`) and
  `Teddy.find` as hand-written SSSE3/AVX2 C (`c/leangrep_teddy.c`). Every proof is about their Lean
  bodies; the compiled program runs the C (suites `memchr`, `teddy` compare the two). The prefilters
  call them, so every regex and line-matching spec rests on this, and their English says so (A-88).
- *Look-around:* `Matches` decides `^`, `$`, `\b` and their kin with the implementation's own
  `LookMatcher.matches`, the function the NFA also calls: the meaning of a look-around assertion is
  that function's (a port of Rust's `look.rs`), not an independent definition.
- `Hyp.agrees` and its variants: when the lazy DFA answers, it answers as the PikeVM does (suites
  `automata-hybrid*`, `hybrid-fwd-ro`).
  Only the SECONDARY specs `core_*_falls_back` rest on it: the PRIMARY regex and line-matching specs
  prove the forward lazy DFA right (`lazy_dfa_forward_search_correct`) instead. It stays open for the
  reverse lazy DFA, which finds where a match starts (`-o`, colours, `--column`, `--json`).

**Wanted, not proved (open obligations).** From PLAN.md Phase 20 "What the phase does not prove" and
the scope of the other phases:
- *leangrep prints exactly the lines rg prints.* The closing theorems stop at the matcher: no theorem
  says that the searcher (`Searcher/Core.lean`) and the printer turn the matcher's answers into exactly
  those lines, counts or file names. Agreement with ripgrep 15.2.0 is tested
  (`SRC/scripts/difftest.sh`, 300 of ripgrep's own integration tests), not proved.
- *The reported match is the one Rust reports* (leftmost-first end), capture groups, the whole search
  with the reverse lazy DFA (used by `-o`, colours, `--column`, `-r`, `--json`, multi-line mode) and
  the iteration over matches: PLAN.md NP-7 ("tier B").
- *The pattern parser and translator are correct.* Not proved; the HIR is the specification, and the
  golden corpora compare the parser and translator with Rust's.
- *Several patterns keep their meaning when joined.* `Config.buildMany` joins the `-e`/`-f` patterns
  into one pattern text as alternatives, as rg does; a pattern that closes its group can change the
  others (`-e 'a)(?x)(?:' -e 'c d'`: the second matches `cd`, in rg too). Not proved (A-92).
- Anchored searches and the "earliest" half search are outside the closing theorems (ripgrep's line
  path uses neither); so are the configuration `utf8Empty = true` and match kinds other than
  leftmost-first.
- *Look-around (`^`, `$`, `\b`) reads the same in a buffer window as in a line searched alone.* Not
  proved (NP-7).
- Directory walking, `.gitignore` parsing, glob parsing, encoding detection and transcoding (UTF-16),
  the command-line flags and the output formats are tested, not proved.

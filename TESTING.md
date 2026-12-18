# TESTING

How this port is tested, what exists today, and what each later task has to add.

| Kind | Command | Checks | State |
|---|---|---|---|
| Unit and suite tests (Lean) | `lake test`, or `lake test -- NAME` | The pure core, against tests ported from Rust and golden data | 50 suites, one per area (`Tests/Main.lean`); 169,696 passed, 0 failed, after the merge of P11.14 and P11.15. The only skips are `regex` 2,800 and `automata-determinize` 46 |
| Regex TOML suite | `lake test -- regex` | The regex engine against regex-automata's own test data | Runner and self-check (P3.1). Ten engine configurations run (`pikevm`, `pikevm-reused`, `meta`, seven `dfa-*` variants): `23954 passed, 0 failed, 3031 skipped` (session 122; the skips are overlapping searches, Unicode word boundaries on non-ASCII haystacks and the expensive tests) |
| Golden data | `lake test -- syntax` | The pure core against records dumped by `tools/oracle` (section 3) | `syntax-ast` compares the parser (P2.2 on); `syntax-hir` the translator (P2.11 on), through the combined `Parser.parse` of `parser.rs` (P2.12 on) |
| Differential tests | `scripts/difftest.sh` | The binary against real rg 15.2.0 | Script, fixture and 2,562 cases (the 26 case files of `testdata/diff/`), all passing against rg 15.2.0 (the merge of P11.14 and P11.15) |
| Rule lint | `scripts/lint.sh` | CLAUDE.md rules that grep can check | Works |
| Benchmark | `scripts/bench.sh` | Wall time of the binary against rg 15.2.0, and a CPU profile (section 6) | 27 cases; baseline of session 118 in PROGRESS.md. Not a test |

Run everything from the repository root.

## 1. The Lean test driver

- Test code lives in `Tests/`. `Tests/Main.lean` lists every suite by name; `lake test` builds
  and runs the `leangrep_test` executable.
- `lake test -- regex syntax` runs the suites whose names start with `regex` or `syntax`. A
  filter that matches nothing is an error.
- A quick look for a reviewer (about 30 seconds once built, not the hour the whole run takes on a
  small machine): `lake test -- memchr flags glob printer searcher` runs the byte search, the command
  line, globs, the printer and the searcher (19 suites, 308,782 checks on 2026-12-14). Lines inside a suite that report failures marked "failures
  expected" check that a statement is false, and pass when it is; the suite's summary line is
  what counts.
- `Tests/Harness.lean` provides `check name cond msg`, `checkEq name actual expected`, `skip n`
  and the per-suite summary line `NAME: P passed, F failed, S skipped`. The exit code is 1 if
  anything failed.
- A reached `panic!` fails the run. Without help, a panic in pure code prints `PANIC` and
  returns a default value, so the test could still pass. The driver therefore runs itself again
  with `LEAN_ABORT_ON_PANIC=1` (Lake cannot set a variable for it), and the runtime then aborts
  at the first panic: a message and backtrace on stderr, exit code 134, and no summary line for
  the suite that was running.
- A test that needs a stdin of its own runs the driver again with a variable set: with
  `LEANGREP_TEST_STDIN_LOG`, `Tests/Main.lean` only logs `Cli.isReadableStdin`'s line and exits
  (`flags-parse`'s `test_stdin_log_line`, P11.18). `test_facade_log_lines` changes the current
  directory with `IO.Process.setCurrentDir` and puts it back in a `finally`.
- `Tests.Rng` (in `Tests/Harness.lean`) is a fixed-seed SplitMix64 generator for property
  tests: `let (x, g) := g.below n`. Same seed, same inputs on every run.
- A skip is never a pass. PLAN.md says for each task which skips may remain.
- New suites: write `def run : TestM Unit` in `Tests/<Name>.lean` and add it to the list in
  `Tests/Main.lean`. Suite names are the ones PLAN.md uses (`memchr`, `bstr`, `syntax-ast`,
  `automata-look`, `searcher`, `glob`, ...).
- Tests that need files create them under a fresh temporary directory and remove it.
- `Memchr.memchr` and `Memchr.memrchr` are `@[extern]` over libc (`c/leangrep_memchr.c`, P13.12),
  each keeping its Lean body as the definition. A call from compiled code, which is what a test
  is, runs the C; `Memchr.findByte` and `Memchr.rfindByte` (not extern) run the Lean loops. Suite
  `memchr`'s `libcDifferential` compares the two (it prints its comparison count). A new C file
  goes in `c/`, gets a `target` and an `extern_lib` in `lakefile.lean`, and a differential test
  against the Lean body of the function it covers; `@[extern]` stays confined to
  `Leangrep/Memchr.lean` and `Leangrep/Os/IO.lean` (`scripts/lint.sh`).
- Suite `aho-corasick` (P18.6a, `Tests/AhoCorasick.lean`): `tables` (the 89 tests of `tests.rs` for leftmost-first, unanchored searches, on the noncontiguous NFA and on the DFA), `againstFindAt` (both automata against the packed Rabin-Karp's `findAt` on random needle sets, from every start and with two ends) and `semantics` (the executable form of the specification the proofs of P18.6b to P18.6g use: `TransWF`, `TrieWF`, `FailWF`, `NextSpec` and the fields of `Sem`, on random needle sets). 180 checks.

### Porting Rust unit tests

PLAN.md names the Rust tests each task must port. Port the inputs and the expected values
literally, keep the Rust test's name as the check name (`searcher/basic1`), and keep them in
the Rust order so a reviewer can compare side by side. If a Rust test cannot be ported
(it tests something skipped), say so in PROGRESS.md; do not drop it silently.

## 2. The regex TOML suite

### Source

regex-automata is tested with TOML files that live in the `regex` repository. Its suite
(`reference/regex-automata-0.4.15/tests/lib.rs`, function `suite`) loads 25 files:

- 22 from `reference/regex-1.13.0/testdata/`: `anchored`, `bytes`, `crazy`, `crlf`,
  `earliest`, `empty`, `expensive`, `flags`, `iter`, `leftmost-all`, `line-terminator`, `misc`,
  `multiline`, `no-unicode`, `overlapping`, `regression`, `set`, `substring`, `unicode`, `utf8`,
  `word-boundary`, `word-boundary-special`;
- 3 from `reference/regex-fowler-1.13.0/`: `basic`, `nullsubexpr`, `repetition` (the crate
  tarball omits them; DECISIONS.md D-002).

`regex-lite.toml` is not part of that suite and is not used.

The format is defined by the `regex-test` crate: `reference/regex-test-0.1.1/lib.rs`, module
documentation. Each `[[test]]` has `name`, `regex` (a string or a list), `haystack`,
`matches`, and optional `bounds`, `match-limit`, `compiles`, `anchored`, `case-insensitive`,
`unescape`, `unicode`, `utf8`, `line-terminator`, `match-kind`, `search-kind`.

### Conversion to JSON

`python3 -I scripts/gen-regex-testdata.py` writes `testdata/regex/<group>.json` (committed;
`fowler/basic` becomes `fowler-basic.json`). It applies everything `RegexTests::load_slice`
does, so the Lean side has no defaults or escapes to handle. Each file is a JSON array with
one test per line:

| Field | Type | Meaning |
|---|---|---|
| `name` | string | `<group>/<name>`, for example `crazy/ranges`. Unnamed tests are numbered from 1. |
| `regexes` | array of strings | The patterns. More than one means a multi-pattern regex; pattern IDs are indices. An empty array is allowed. |
| `haystack` | string | The haystack bytes in hexadecimal, after unescaping. May be invalid UTF-8. |
| `bounds` | `[start, end]` | Byte range to search. Defaults to the whole haystack. |
| `matches` | array of `{"id": n, "spans": [...]}` | Expected matches in order. `spans[0]` is the overall match; later entries are capture groups, `null` for a group that did not participate. |
| `match_limit` | number or `null` | Stop after this many matches. |
| `compiles` | bool | `false` means building the regex must fail. |
| `anchored` | bool | Run an anchored search (match must begin at `bounds[0]`). |
| `case_insensitive`, `unicode`, `utf8` | bool | Syntax options. `utf8` also means matches, including empty ones, must not split a code point. |
| `line_terminator` | number | The byte `(?m:^)` and `(?m:$)` treat as the line terminator. |
| `match_kind` | `"leftmost-first"` or `"all"` | No test uses `"leftmost-longest"`. |
| `search_kind` | `"leftmost"`, `"earliest"` or `"overlapping"` | |

Counts: 1,175 tests. 1,102 are leftmost-first and 73 are `all`; 1,089 are leftmost searches,
9 earliest and 77 overlapping; 53 do not have exactly one pattern (50 have several, 3 have
none); 5 have `compiles = false`; 133 have `utf8 = false`; 181 have `unicode = false`; 328
are anchored. The suite checks these counts (`regex/decode/counts`).

Regenerate only when the reference versions change. The script is the single place that
knows the TOML format; do not parse TOML in Lean.

### Runner design (task P3.1)

Follow `reference/regex-automata-0.4.15/tests/nfa/thompson/pikevm/suite.rs`:

1. **Engine as a value.** An engine is a name plus a function from a test to "skip",
   "compile error" or a compiled regex. The suite takes a list of engines, so the PikeVM
   (P3.9) and the `meta` facade (P3.11) are tested by the same code.
2. **Expansion.** Every test with `compiles = true` is run three times, as `is_match`, `find`
   and `captures`, and reported as `name/is_match` and so on.
3. **Configuration from the test.** Syntax: `case_insensitive`, `unicode`, `utf8`, line
   terminator. NFA: `utf8`, a look-matcher with the line terminator. Engine: match kind.
   Search: the `bounds` as the input span, anchored or not.
4. **Comparison**, as `TestRunner::test` in `regex-test` does:
   - `is_match`: the engine's answer equals "expected `matches` is not empty";
   - `find`: the list of `(pattern id, start, end)` equals the expected list, taking at most
     `match_limit` matches from the iterator; an earliest search sets "earliest" on the input;
   - `captures`: the list of `(pattern id, all group spans)` equals the expected list;
   - `compiles = false`: the test passes only if building the regex fails.
5. **Skips**, the same as the Rust PikeVM suite plus our scope:
   - `match_kind` the engine does not support (none of the data needs leftmost-longest);
   - `search_kind = "overlapping"`: 77 tests. There is no plan to port
     `which_overlapping_matches`, because globset is ported without regex sets (D-013). If a
     later task needs it, these tests come back.
   - nothing else. In particular `utf8 = false`, `unicode = false`, multi-pattern, earliest,
     anchored and bounded tests all apply, and `expensive` applies but may be slow.
6. **Output.** One line per failure with the test name, the pattern, and expected versus
   actual. Skips are counted per reason and printed in the summary.

Target after P3.10: 1,098 tests in three expansions with 0 failures and 77 skipped.

**As built (P3.1).** `Tests/RegexSuite.lean`. To add an engine, write an `Engine` (`name`,
`compile : RegexTest → Except String CompiledRegex`) and add it to `engines`. `compile`
returns `.skip reason` for tests it does not run (the overlapping ones, or a name it
blacklists, as `meta/suite.rs` does for `earliest/`), an error when the regexes fail to
build, or `.compiled run`, where `run` looks at `additionalName` (`is_match`, `find`,
`captures`) and returns a `TestResult`. The helpers of regex-automata's `tests/lib.rs`
(`create_input`, `testify_captures`, `untestify_kind`) need engine types and come with P3.9.

**As built (P3.9, P3.10).** `createInput`, `testifyCaptures`, `untestifyKind` and the engine
`pikevm` (its configuration is `configure_pikevm_builder`'s, with Rust's `syntax::Config`
written as the parser options it sets; `find` and `captures` run `find_iter` and
`captures_iter`, earliest when the test says so, up to `match_limit`, as `run_test` does). It
skips `leftmost-longest` tests (none in the suite) and overlapping ones (77; Rust runs them with
`which_overlapping_matches`, not ported). The summary prints `regex: pikevm: N tests run`
(unexpanded tests not skipped at compile time): 1,098.

**As built (P3.11).** The engine `meta` is `configure_meta_builder` and `run_test` of
`tests/meta/suite.rs`, over `Meta.Regex` with fresh caches. Rust runs the meta suite five
times with DFA engines switched off one by one; those knobs are ignored here (D-006), so one
run stands for all five. Rust blacklists the `earliest/` group for `meta`; the facade ran them
and passed until P12.11 made `abc|a` and `aba|a` literal (`Pre`) searches, which ignore `earliest`:
`earliest/no-leftmost-first-*` are skipped now, the `look-*` ones still run. Same skips as `pikevm`: `regex: meta: 1098 tests run`.
Skips are counted per expansion, so an overlapping test that compiles counts three times.
`regex/self/*` checks the comparison with a table engine, and `regex/decode/*` the decoder.

**As built (P12.3).** The engine `pikevm-reused` is `pikevm` with a used cache, not a Rust
engine. It runs each expansion on a new cache and again on one that six searches used first:
`is_match`, `find` and `captures` (anchored) on another haystack, then `captures`, `find` and
`is_match` on the test's own, so that the slot width changes in both directions. The two
results must agree, and must be the expected ones. Rust's closure owns one cache for all its
searches; `pikevm` and `meta` start each expansion on a new one. Same skips as `pikevm`:
`regex: pikevm-reused: 1098 tests run`. A mutation that left capture slots unrestored failed
109 of its expansions and 105 of `pikevm`'s.

**As built (P16.2).** The engines `dfa-unminimized_default`,
`dfa-unminimized_specialized_start_states` and `dfa-unminimized_no_byte_class` are the Rust
tests of the same names in `reference/regex-automata-0.4.15/tests/dfa/suite.rs`, through one
function (`dfaEngine`, the test's own options as a `Dense.Config`). Each is a
`Dfa.Regex` (a forward and a reverse dense DFA) configured by `configure_regex_builder`
(`suite.rs:342-375`): start kind from the test's `anchored`, the test's match kind,
`unicode_word_boundary(true)`; `is_match` and `find` as its `run_test` runs them.

- Expansions: `is_match` and `find` only (`Engine.expansions`). A DFA has no captures, and
  Rust's third expansion, `which`, is a skip except for overlapping tests.
- Skips, each counted and printed, per expansion: overlapping tests (as for `pikevm`; 154);
  names containing `expensive` (Rust's `.blacklist("expensive")`, a substring of the full
  name: 44 tests, the 2 of `expensive/` and fowler's 42 `repetition-expensive*`; 88); a
  test with a non-ASCII haystack and a pattern whose HIR has a Unicode word boundary
  (`suite.rs:285-291`: the DFA would stop at a quit byte; 92). `regex: dfa-...: 1008 tests
  run` for each.
- Also as built (P16.3): `dfa-minimized_default` and `dfa-minimized_no_byte_class`, the same
  way, with the same skips.
- Also as built (P16.4): `dfa-sparse_unminimized_default` (both DFAs through `to_sparse`) and
  `dfa-sparse_serialization_unminimized_default` (then written to bytes and read back by
  `Sparse.DFA.fromBytes`, once at compile time where Rust reads them again for each test),
  with the same skips.
- Not planned: `unminimized_prefilter` and `sparse_unminimized_prefilter` (prefilters, Phase
  12), `unminimized_nfa_shrink` (`range_trie.rs`, D-024), `serialization_unminimized_default`
  (no dense reader, P16.4).
- Before the dense DFA exists, P15.8 checks the determinizer's transition function on the
  same data with a walk written in the test (`automata-determinize`, not an engine of this
  suite): forward for the end of the first match, backward over a reverse NFA for its start.
  Session 91: 1,045 forward walks, 650 reverse walks (first match not empty), 46 skipped by
  the Unicode word boundary rule; five hand-written walks pin the order of a union's
  alternates, which no suite test reaches (the HIR factors common prefixes).

**As built (P17.4).** The seven engines `hybrid-default`, `hybrid-prefilter`,
`hybrid-starts_for_each_pattern`, `hybrid-specialize_start_states`, `hybrid-no_byte_classes`,
`hybrid-no_cache_clearing` and `hybrid-min_cache_capacity` are the tests of the same names in
`reference/regex-automata-0.4.15/tests/hybrid/suite.rs`, through one function (`hybridEngine`, over
`hybridBuild`). Each builds a `Hybrid.Regex` (a forward and a reverse lazy DFA) as `configure_regex_builder`
(`:244-267`) does: the test's syntax and Thompson options, its match kind, `unicode_word_boundary(true)`.
The `prefilter` engine gives the DFA the prefilter of the prefix literals where there is one (339 of
the 1,046 regexes it builds: printed as `regex: hybrid-prefilter: N of M regexes built with a
prefilter`, and checked); `no_cache_clearing` is `minimum_cache_clear_count(0)`, so a clear is a
failure; `min_cache_capacity` is `cache_capacity(0)` with `skip_cache_capacity_check`: the engine that
clears and saves states all the time.

- Expansions are Rust's `EXPANSIONS`: `is_match`, `find` and `which`. A search error is a failure
  (Rust's `unwrap` panics). Skips, each counted and printed with the engine's name: overlapping tests
  (231 expansions: 77 tests), the `which` expansion of every standard search (1,046; Rust skips it
  too), a Unicode word boundary in a non-ASCII haystack (138: 46 tests), and
  `expensive/regression-many-repeat-no-stack-overflow` for every engine but `min_cache_capacity` (3:
  Rust's `blacklist`, it exceeds the default cache capacity). Each engine prints
  `regex: <engine>: N tests run` (1,051; `min_cache_capacity` 1,052) and `regex: <engine>: P passed, F
  failed, S skipped` (2,097 passed, 0 failed, 1,418 skipped; `min_cache_capacity` 2,099, 0, 1,416).
  Every test that is not skipped runs: none is left out for run time (the whole suite is about 105
  seconds, `min_cache_capacity` the slowest).
- **One cache for all of a test's expansions** (`CompiledRegex.compiledAll`: the runner hands the
  expansions together, in order, and takes one result for each). Rust's `TestRunner::test_iter`
  calls the compile closure once for each expanded test, so its cache is new for each expansion;
  PLAN.md P17.4 asks for one cache for all of a regex's expansions (a stricter test: a cache that
  earlier searches filled must give the same answers, and a clear count runs on). The engine
  `hybrid-no_cache_clearing` and `min_cache_capacity` therefore count clears across the expansions.
  `regex/hybrid/shared-cache/*` proves the sharing: a probe regex at the smallest capacity that
  clears twice in `is_match` and twice in `find`, with two clears allowed, passes `find` alone and gives
  up when `find` follows `is_match` on one cache (`[pass, fail (gave up), skip]` against `pass` for each
  alone), and the clear counts of the caches `hybridRunAll` leaves say the same. A mutation that gave
  each expansion a new cache failed those three checks and nothing else.
- Not ported: `nfa_shrink` (`range_trie.rs`, D-024), `try_search_overlapping` and the `which` search.

### Suite `regex-spec`: the engine against its specification (PLAN.md Phase 20)

Not a port of a Rust test. P20.1 adds it (`Tests/RegexSpec.lean`). It runs the specification of PLAN.md Phase 20, the HIR's
semantics over bytes, in its runnable form `matchEndsB`. The block between `-- BEGIN matchEndsB` and `-- END matchEndsB` is the same
text as in `LeangrepProofs/RegexSyntax/Hir.lean`, and `scripts/lint.sh` compares the two.

**What it runs on.** The regex suite's leftmost-first, non-overlapping tests with haystacks of at most 300 bytes, and 4,000
fixed-seed random patterns and haystacks (`corpus`). The matcher's checks use 3,000 more random patterns with haystacks that hold a
line terminator.

**What it checks.** Each check is named after the Phase 20 theorem whose statement it runs in decidable form, with a floor on its
count (about 95% of session 272's). It checks:
- the meta regex's half search, `isMatch`, and a cache other searches used;
- `isImpossible`, the HIR's properties, `nonMatchingBytes`, the strip, and the prefix and inner literals;
- the NFA's well-formedness and acceptance from each start state (a breadth-first search over `NFA.Step`);
- the PikeVM's half search and `isMatch`, the prefilter's skip, and the forward lazy DFA;
- that the translator's output and the matcher's HIRs are well formed (`TranslatesWFOn`), and that one pattern's
  translation is not (`[^\x{D7FF}\x{E000}]`, A-88);
- the matcher's `buildMany`, `findCandidateLineWindow` and `shortestMatchAt`, on one cache threaded through every call.

A mismatch is a false statement or a bug (Phase 13 rule 2), never a reason to change a floor or a check. P20.6 and P20.15 each add one
check: `Hir.eqb` against the derived `==`, and the new `searchHalfNofail` against the old. As P20.1 adds it: `regex-spec: 26 passed,
0 failed, 0 skipped`, in about 30 seconds.

### Suite `printed-lines`: the printed lines against the statement (PLAN.md Phase 22)

Not a port of a Rust test. P22.1 adds it (`Tests/PrintedLines.lean`). It runs the statement of PLAN.md Phase 22 before it is
proved: a plain search through `Searcher.searchReaderWith` (the reader path the program runs for a file), with the standard
printer's plain sink, writes exactly `printedLinesB` of the input, each line whose content the matcher's HIR matches, in order,
with its terminator. The block between `-- BEGIN printedLinesB` and `-- END printedLinesB` is the same text as in
`SPEC/LeangrepSpec/Defs/Searcher/Printed.lean`, and `scripts/lint.sh` compares the two; `Hir.matchEndsB` is suite
`regex-spec`'s copy.

**What it runs on.** Twelve matcher configurations (without and with rg's line terminator, which turns the fast path on, `-w`,
`-x`, `crlf`, `-i`, `-F`, and the CLI's own, `multiLine` on, plain and with `-w`), 20 patterns (haystack, line and CRLF-aware anchors, empty matches, word boundaries, Unicode), ten
inputs from empty to over 64 KiB, five ways of splitting the reads (`ScheduleReader`), and line buffers of 16 and 64 bytes
besides the default one; then 1,548 variants of the fields the statement's hypotheses leave free (BOMs with sniffing off, binary
detection on inputs without the byte, the printer's heading, separators, colours with `ansi = false` and its other unpinned
fields, pattern arrays of two, three and no patterns, an output that already holds bytes).

**What it checks.** `printed-lines/search = printedLinesB` within the statement's hypotheses, with floors of 9,000 comparisons
and 900 variants. Four controls, so that the comparison and each hypothesis can fail: `printed-lines/control`, a wrong
statement (lines matched with their terminator) must differ at least 100 times; `control/NoCRLFAnchor`, the patterns with a
CRLF-aware anchor must differ at least 10 times; `control/bom`, the three UTF-16 BOM inputs with sniffing on must all differ;
`control/lineTerminator`, a matcher with a NUL line terminator must be refused. P22.3 to P22.7 add checks of their statements.
As of session 491: `printed-lines: 5 passed, 0 failed, 0 skipped`, 31,275 comparisons, 1,548 variants, and 4,099, 60 and 3
control differences, in about a minute.

## 3. Golden data from the reference crates

For pure-core layers that have no end-to-end test yet (DECISIONS.md D-012).

- `tools/oracle/` is a small Cargo project. It depends on the crates in `reference/` **by
  path**, so it runs the exact pinned versions and builds offline:
  `cargo build --offline --locked --manifest-path tools/oracle/Cargo.toml`. Its `target/` is
  gitignored.
- Each subcommand reads a corpus on stdin and writes JSON lines, one record per line.
  `scripts/gen-golden.sh [NAME...]` builds the helper, feeds each subcommand its corpus and
  writes `testdata/golden/<name>.jsonl`. The golden files are committed, so `lake test` needs
  neither cargo nor `reference/`. Output is deterministic: rerunning gives identical files.
- `Tests/Golden.lean` loads a golden file (`Golden.load "syntax"`) and has `fnv1a64` and
  `Text` (a string stored verbatim or as length and hash, with `Text.matches`).
- Subcommands: `syntax` (P2.1), `unicode-class` (P2.8), `nfa` (P3.7), `glob` (P7.2) and
  `dfa` (P16.1), `hybrid` (P17.1; its walk lines P17.2, search lines P17.3, regex lines P17.4), `sparse-dfa` (P15.3), `dfa-search` (P15.4), `graphemes`
  (P15.5), `utf16` (P11.14a), `rank` (P12.4a) and `literal` (P12.4b), below. Add a subcommand when a task needs one, add its line to
  `scripts/gen-golden.sh`, and say so in PROGRESS.md.
- Long strings (a Unicode class prints thousands of ranges) are stored as length plus FNV-1a
  64-bit hash; the Lean test hashes its own output the same way.
- A golden file is regenerated only by its subcommand, never edited by hand. If our output
  disagrees with a golden record, our code is wrong.
- The helper is test tooling. It is never linked into `leangrep`.

### `syntax.jsonl` (suites `syntax-ast`, `syntax-hir`)

Corpus (`scripts/syntax-corpus.py`): the 659 distinct regexes of `testdata/regex/`, the string
literals passed to the test helpers (`parser`, `parser_octal`, `t`, `t_bytes`, `props`, ...)
in the test modules of regex-syntax's `ast/parse.rs` and `hir/translate.rs`, and a short list
of whole patterns for error kinds those tests only reach through a sub-parser (flag errors,
`InvalidLineTerminator`), plus `(?x)` patterns with whitespace and comments at each place the
parser skips them inside classes and repetitions (session 11; the test modules have almost
none, and mutations there went unnoticed without them), plus the doc-example patterns of
`Properties` and a few patterns for properties nothing else reaches (session 16: look sets
intersected across branches, lengths past `usize::MAX`) and for the translator (session 17:
a non-ASCII line terminator with UTF-8 on, `(?-u)\x7F`). Every pattern runs under ten
configurations: default; `utf8=false` (rg's own setting); `unicode=false, utf8=false`;
case-insensitive; multi-line; CRLF with multi-line; ignore-whitespace; octal;
`dot_matches_new_line` with `swap_greed`; line terminator NUL with `utf8=false`. Patterns from
`parser_nest_limit`, `parser_empty_min_range`, the line-terminator list and the `x`-mode
nest-limit list also get one record with those options. 13,209 records.

`syntax-hir-build` (`Tests/SyntaxHirBuild.lean`) also reads this file before the translator
exists: `goldenCases` lists patterns with an HIR built by hand, which must print as the
record's `hir`, and whose 12 properties must each equal the record's `props`.

When the printed AST cannot show a difference (a span inside a node, the shape of nested
repetitions), choose an extra pattern whose *error* shows it: an error span, or a tight
`nest_limit`. New patterns go at the end of `EXTRA`, so existing records keep their order.

| Field | Meaning |
|---|---|
| `pattern` | The pattern. |
| `config` | Options that differ from the builder defaults, named as Rust's builder methods (`utf8`, `nest_limit`, `line_terminator`, ...). `Record.fromJson?` turns them into `ParserConfig` and `TranslatorConfig`. |
| `ast` or `ast_error` | The AST's `Display` string, or `{"kind": "GroupUnclosed", "span": [offset, line, column, offset, line, column]}` (Rust `ErrorKind` variant name without its payload). |
| `features` | AST node kinds used: `empty`, `literal`, `dot`, `assertion`, `concat`, `alternation`, `group`, `flags` (any flag item), `repetition`, `class-perl`, `class-unicode`, `class-bracketed` (each also counted inside brackets), `ignore-whitespace` (the configuration, or `x` in any flag group). For a pattern that fails to parse there is no AST, so the list is a conservative guess from the text that holds only the features after `flags`. P2.2 to P2.5 selected records by this list. |
| `hir`, or `hir_len` and `hir_hash`, or `hir_error` | Only when the AST parsed. The HIR's `Display` string; when longer than 2,000 bytes, its byte length and FNV-1a hash in 16 hex digits; or the translation error, as for `ast_error`. |
| `props` | With `hir`: every `Properties` accessor (`minimum_len`, `maximum_len`, `look_set*` as bits, `is_utf8`, `explicit_captures_len`, `static_explicit_captures_len`, `is_literal`, `is_alternation_literal`). |

How `syntax-ast` compares (`Tests/SyntaxGolden.lean`): a record whose `features` are all in
`astSupported` is parsed with its configuration; the printed AST must equal `ast`, or the
error's kind (`astKindName`) and span must both equal `ast_error`. Since P2.5 every feature
is supported and no record is skipped. The suite also runs the round-trip tests of
`ast/print.rs` (`printTests`), the `parse_decimal` and successful `parse_unicode_class` tests
of `ast/parse.rs` on the sub-parsers, and `CaptureLimitExceeded` with the parser's capture
index started at the limit (the two AST error kinds absent from the golden data are
`DecimalEmpty`, reachable only through the sub-parser, and that one).

### `unicode-class.jsonl` (suite `syntax-unicode`)

Corpus (`scripts/unicode-class-corpus.py`, one pattern per line), read from regex-syntax's
`unicode_tables/property_names.rs` and `property_values.rs` rather than from our converted
tables: `\p{alias}` for every property name alias; three more spellings of each canonical
property name (upper case with `-`, an `Is ` prefix with spaces, a non-ASCII letter inserted);
`\p{name=value}` for every value alias of the seven properties with values, the property named
by each of its aliases in turn; `\p{Name:value}` for every canonical value, in the four
spellings in turn; every General_Category and Script value alias alone; `\pX` for every ASCII
letter; and a short list of special names (`Any`, `Assigned`, `isc`, `cf`, ...) and errors.
The oracle parses and translates each pattern with default options, so it gets exactly what
`unicode::class` returns (that module is private). 2,584 records, 510 of them errors.

| Field | Meaning |
|---|---|
| `pattern` | The pattern, always one `\p` class. Every pattern parses. |
| `ranges`, `hash` | The class's range count, and the FNV-1a hash (16 hex digits) of its ranges written `<start>-<end>\n` in lower-case hex. An empty class (`Hir::fail`) and a one-scalar class (a literal) are read back as ranges. |
| or `error` | The translator's `ErrorKind` name: `UnicodePropertyNotFound` or `UnicodePropertyValueNotFound`. |

The suite parses each pattern with our parser, builds the `ClassQuery` as the translator's
`hir_unicode_class` does, calls `Unicode.class`, and compares count and hash, or the error.

### `nfa.jsonl` (suite `automata-nfa`)

The oracle links `regex-automata` too (features `std, syntax, nfa-thompson, unicode`; its
crates.io dependencies are patched to the copies in `reference/`). Corpus:
`scripts/nfa-corpus.txt`, written by hand, one NFA per line: `all`, `implicit` or `none` (the
`WhichCaptures`), or `reverse` (P14.1: captures `none`, `reverse(true)`, `shrink(false)`),
then each pattern, separated by tabs; `#` lines are comments. New lines go at the end. Each
line is compiled by `NFA::compiler().configure(..).build_many(..)` with the default
configuration apart from those options.

| Field | Meaning |
|---|---|
| `which_captures`, `patterns` | The corpus line. |
| `reverse` | `true` on a `reverse` line (whose `which_captures` is `none`); absent otherwise. |
| `debug` | The NFA's `Debug` form, ending in its "transition equivalence classes" line (since P15.6: the byte classes of every NFA, forward and reverse); compared with `NFA.toDebug`. |
| or `error` | The `BuildError`'s message. |

### `glob.jsonl` (suite `glob`)

The oracle links `ripgrep/crates/globset` by path with default features off (no `log`); `bstr`
and `regex-automata` are patched to the `reference/` copies. Corpus:
`scripts/glob-corpus.py`, from `reference/`: `path<TAB><hex>` lines, then `glob<TAB><hex>`
lines. Globs: every glob of `glob.rs`'s `matches!` and `nmatches!` cases, then every gitignore
line in ripgrep's tests (`ignored!`/`not_ignored!` of `ignore/src/gitignore.rs`, the files
`ignore/src/dir.rs` and `tests/*.rs` write whose name contains `ignore` or `exclude`, and
`ignore/tests/*.gitignore`), without comments, blank lines or duplicates. Paths: those of the
`matches!` cases, then `EXTRA_PATHS` (separators, hidden files, case, extensions, backslashes,
non-ASCII, newlines). New paths go at the end of `EXTRA_PATHS`. Every glob is built under the
four option sets of `GLOB_OPTS` in the oracle: none, `litsep`, `litsep,casei`,
`nobsesc,ealtre`. 219 globs, 136 paths: 876 records, 118,461 (glob, options, path) checks.

The first record is `{"paths": [...]}`. Every other record:

| Field | Meaning |
|---|---|
| `glob`, `opts` | The glob and its option set (comma-separated). |
| `regex`, `matches` | `Glob::regex`, and one `0` or `1` per path: `compile_matcher().is_match(path)`. The test checks the matcher and a one-glob `GlobSet`. |
| or `error` | The build error's `Display`. |

### `sparse-dfa.jsonl` (suite `automata-dfa`)

The oracle enables regex-automata's `dfa-search` feature (no new crate). Corpus:
`scripts/sparse-dfa-corpus.py`, which reads the grapheme file's layout to place its cases. One
line per case, tab-separated: `file <name>` (a file of `testdata/dfa/`, whole), `prefix <name>
<len>` (its first `len` bytes), `corrupt <name> <offset> <hex>` (the bytes written at the
offset). Each is read by `sparse::DFA::from_bytes` in a `catch_unwind` (a panic would be the
error `"panic"`; none occurs). 4 files, 30 corruptions, 202 prefixes: 236 records. New
corruptions go at the end of the script's list.

| Field | Meaning |
|---|---|
| `kind`, `file`, and `len` or `offset` and `bytes` | The corpus line. |
| `error` | The `DeserializeError`'s `Display`. |
| or `nread`, `debug_len`, `debug_hash` | Bytes read; the `Debug` form as length and FNV-1a hash, compared with `DFA.toDebug`. |
| `state_len`, `pattern_len`, `start_kind`, `alphabet_len` | From the `Debug` form, `pattern_len()`, `start_kind()`, `byte_classes().alphabet_len()`. |
| `has_empty`, `is_utf8`, `is_always_start_anchored` | The flags. |
| `universal_unanchored`, `universal_anchored` | `universal_start_state`, or `null`. |

### `dfa-search.jsonl` (suite `automata-dfa`)

Corpus: `scripts/dfa-search-corpus.py`. One line per search, tab-separated: a file of
`testdata/dfa/`, `fwd` or `rev`, the anchored mode `yes` or `no`, earliest `0` or `1`, the span's
start and end, the haystack in hex. 23 haystacks (ASCII, multi-byte scalars, combining marks,
regional indicators, CRLF, Hangul, a ZWJ sequence, invalid UTF-8 at the start, middle and end,
empty), each on the forward grapheme and word DFAs (`try_search_fwd`) and the reverse grapheme
DFA (`try_search_rev`), anchored, over the whole haystack, every start to the end, 0 to every
end, and `1..len-1`, with earliest on every other span; then 9 unanchored searches. 1083
records.

| Field | Meaning |
|---|---|
| `file`, `dir`, `anchored`, `earliest`, `start`, `end`, `haystack` | The corpus line. |
| `match` | `[pattern, offset]` of the half match, or `null`. |
| or `error` | The `MatchError`'s `Display` (PLAN.md said `Debug`; `Display` is what the port already has, and tells the same). |

### `dfa.jsonl` (suite `automata-dfa`)

The oracle enables regex-automata's `dfa-build` feature (no new crate). Corpus:
`scripts/dfa-corpus.txt`, by hand: one dense DFA per line, the options (comma-separated, or
`-`) then each pattern, tab-separated. Options: `minimize`, `accelerate`, `anchored`,
`unanchored`, `both`, `all`, `each`, `noclasses`, `uwb`, `specialize`, `reverse` (Thompson),
`quit=<byte>`, `lineterm=<byte>` (syntax and look matcher), `utf8=false` (syntax and Thompson),
`dfa-size=<n>`, `det-size=<n>`; bytes in decimal. Acceleration is off unless `accelerate` is
given. Built by `dense::Builder::build_many` (captures off). P16.1: the patterns of
`nfa-corpus.txt` without a Unicode word boundary, then start kinds, match kinds, `each`, byte
classes, line anchors and word assertions, quit bytes, edge cases, size limits: 168 records.
P16.2: 47 lines with `accelerate` (Unicode and byte-level classes, so that normal, match and
start states loop on all but one to four bytes or a space): 215 records. P16.3: the
`minimize` lines: 401 records. P16.4: no new lines; every record of a built DFA gains its
serialised bytes.

| Field | Meaning |
|---|---|
| `options`, `patterns` | The corpus line. |
| `debug`, or `debug_len` and `debug_hash` | The `{:#?}` form (premultiplied IDs), verbatim up to 2,000 bytes. Compared with `DFA.toDebug (alternate := true)`. |
| `state_len` | From the `Debug` form. |
| or `error` | The `BuildError`'s `Display`. |
| `dense_len`, `dense_hash` | `to_bytes_little_endian` of the DFA, after Rust's alignment padding (P16.4). Compared with `DFA.toBytesLittleEndian`. |
| `sparse_len`, `sparse_hash`, or `sparse_error` | `to_sparse` then `to_bytes_little_endian`, or the `to_sparse` error. |

`automata-dfa` also compares three DFAs with bstr's files byte for byte (`testdata/dfa/`,
P16.4): `whitespace_anchored_fwd` and `_rev` (`\s+`), `regional_indicator_rev`
(`\p{gcb=Regional_Indicator}`, reversed), each built with `minimize` and anchored starts.

### `hybrid.jsonl` (suite `automata-hybrid`)

The oracle enables regex-automata's `hybrid` feature (no new crate). Corpus:
`scripts/hybrid-corpus.txt`, by hand: one lazy DFA build per line, the options
(comma-separated, or `-`) then each pattern, tab-separated. Options: `all`, `each`,
`noclasses`, `uwb`, `specialize`, `reverse` (Thompson), `quit=<byte>` (repeatable) and
`quit=<lo>..<hi>` (inclusive), `cap=<bytes>`, `skipcheck`, `lineterm=<byte>`, `utf8=false`;
a byte is decimal or `0x` hex. Every pattern must compile. The oracle compiles the NFA once
(`thompson::Compiler`, captures off, as `hybrid::dfa::Builder::build_many` does), asks
`Config::get_minimum_cache_capacity` of it, then `build_from_nfa` with a clone. It uses only
the public API (`reference/` is read-only), so the quit set, a private field, is seen through
the byte classes. P17.1: 92 records.

| Outcome | Fields |
|---|---|
| The build succeeds | `min` (the minimum capacity), `pattern_len`, `stride2`, `alphabet_len`, `classes` (the class of each of the 256 bytes). |
| The build fails after the minimum is known (the capacity) | `min`, `error` (`BuildError`'s `Display`). |
| The quit set stops the minimum from being computed (a Unicode word boundary with the quit bytes not covering 0x80 to 0xFF) | `min_error`, `error` (the same text). |

Every record also has `options` and `patterns`. `automata-hybrid` runs each line two ways, on
the NFA the minimum was asked for and through `Builder.buildMany`, and both must give the
record. It also checks, as the records cannot, the port's quit set against the options (with
every byte from 0x80 added under `uwb` when the NFA has a Unicode word boundary) and that no
quit byte shares a class with a byte that is not one. The four lines of
`(?P<x>a)(b|c)+d` at its minimum (619) and one byte below, each with and without
`skipcheck`, were written after a first run gave the minimum; the test checks the capacities
against each record's `min`, so a corpus that drifts fails. The pattern has a group, and the
test shows that with captures on the NFA has more states and a larger minimum.

#### Walks: `hybrid-walk.jsonl` (P17.2)

The same subcommand `hybrid` also reads walk lines, from `scripts/hybrid-walk-corpus.py`
(a generator, as `dfa-search-corpus.py`; the golden name is `hybrid-walk`, so
`scripts/gen-golden.sh hybrid-walk` regenerates it). A walk line is
`walk\t<build options>\t<walk options>\t<pattern>\t<pattern>...`. The build options are those
of the build corpus plus `maxclears=<n>` and `bytesper=<n>` (`minimum_cache_clear_count`,
`minimum_bytes_per_state`). Walk options, comma-separated: `rev` (a reverse walk), `anch=yes` or
`anch=<n>`, `span=<lo>..<hi>`, `win=<n>` (the haystack's logical start: Rust has no such thing,
so the oracle walks `hay[n..]` with the span moved back, and the port walks the whole haystack
with `haystackStart = n`), `hay=<hex>`, `then=<hex>` (repeatable: a further haystack walked
whole on the same cache) and `reset` (`Cache::reset` before each `then`). The oracle builds the
DFA with `hybrid::dfa::Builder` (captures off), then `start_state` of the configuration
`start::Config::from_input_forward` (or `_reverse`) gives, `next_state` on each byte of the span
(from its end when `rev`) and `next_eoi_state`; only the public API. A record has `options`,
`walk_options`, `patterns`, `mem0` (a new cache's `memory_usage`) and `walks`, one object per
walk with `ids` (each ID as the derived `Debug` prints it: `LazyStateID(n)`, the raw value with its
tag bits), `matches` (`[index, match_len, [patterns]]` for each match state, read at once because
a clear makes older IDs invalid), `clears` (`Cache::clear_count` after the walk) and `error` (the
`Display` of the start or cache error, the walk stopping there). A DFA that does not build is
`build_error` and no walks (a Unicode word boundary without `uwb`; only four of the dense corpus's
lines are such: the walks of the word assertions are built with `uwb` or `(?-u)`, and the suite
requires walks of every look-behind byte, a word byte and a non-word byte among them). 1021 records:
4 build errors, 95 with a chained walk, 15 with `reset`, 94 with a cache that cleared (the capacity
sweeps of `abcde` and `abcx`, and of two patterns over a 120-byte haystack, are in them).

`automata-hybrid` compares every record ID for ID (the `Debug` string, the matches, the error
text and the clear count; `mem0` against a new port cache), the 99 whose cache cleared or gave up
included (P17.2 compared those in the kind of each state and their patterns only, while the
memory count lacked the determinizer's stack; P17.3b models it, D-031). Every default-capacity
record is walked again on the smallest cache (`cap=0 skipcheck`) and must give the same kinds, and
`cacheInvariants` (the sentinels loop, the map and the table agree, every known transition is
what `Util.Determinize.next` computes) runs on the cache after every walk. Beyond the corpus the
suite scans capacities for the cases the corpus cannot place: a clear on an unknown edge with the
source saved (and the source's old offset taken by another state), an edge whose destination
exists while a new state does not fit, a `reset` onto a DFA with another stride and pattern count,
the `maxclears` and `bytesper` policies (with the search progress a loop would keep), and the
start table.

#### Searches: `hybrid-search.jsonl` (P17.3)

The `hybrid` subcommand also reads `search` lines, from `scripts/hybrid-search-corpus.py` (the
golden name is `hybrid-search`: `scripts/gen-golden.sh hybrid-search`). A line is
`search\t<build options>\t<search>;<search>;...\t<pattern>\t<pattern>...`: one DFA and a chain
of searches on one cache (the cache is what makes give-ups and clears repeatable). Build options
are those of the walk lines. A search is comma-separated options: `rev` (`try_search_rev`),
`anch=yes` or `anch=<n>`, `earliest`, `span=<lo>..<hi>`, `win=<n>` (the haystack's logical
start: Rust has no such thing, so the oracle searches the slice `hay[n..]` with the span moved
back by `n` and rebases the offset of the match or of the error by `n`; the port searches the
whole haystack with `haystackStart = n`), `hay=<hex>` (kept for the searches after it) and
`reset` (`Cache::reset` before the search). The oracle uses only the public API
(`try_search_fwd`/`try_search_rev`, `MatchError::kind`). A record has `options`, `searches`
(the line's, joined by `;`), `patterns` and `results`, one object per search: `match` (`[pattern,
offset]` or null) or `error` (`kind` `quit` with `byte` and `offset`, `gave_up` with `offset`,
`haystack_too_long`, `unsupported_anchored` with `mode`), and `clears` and `mem` (the cache's
`clear_count` and `memory_usage` after the search). A DFA that does not build is `build_error`.
5,818 records, 62,894 searches in the sections: every span of eight haystacks over sixteen
patterns (look-around, several patterns, `all`, `each`, `specialize`, `noclasses`, `uwb`),
forward and on a `reverse` DFA, unanchored and anchored, with and without window origins at
the start, one before and halfway; empty spans inside multibyte encodings with UTF-8 mode on
and off; a quit byte just outside each edge of an interior span, and Unicode word boundaries
with non-ASCII bytes around; several patterns, `each`, a pattern out of range and anchored
without `each`; give-up policies on the smallest cache (`maxclears=0`, every span of a
haystack on one cache, a reset in the middle); and the efficiency policy on 400-byte
haystacks and moderate capacities, where the bytes searched since the last clear decide
whether a clear succeeds; and the same decision at the end-of-input transition (a first search
that makes the cache clear once, then a run of known transitions and a byte that needs a new
state, over a sweep of run lengths and `bytesper`); and the cache capacity swept from the
minimum over 1,500 bytes (steps of 11, and of 25 with one clear allowed) for patterns whose
closures drive the determinizer's stack to 13, 20, 30, 38, 60, 100 and 118 elements: `(?i)`
alternations of 13, 20 and 60 words, and sets of 30 and 100 patterns (an alternation of plain
literals does not: the Thompson compiler makes it sparse transitions). 1,970 records.

`automata-hybrid-search` runs each record's chain on one port cache and compares every outcome
(kind, byte, offset, pattern) and the clear count. It counts what the records cover, with a
floor for each: misses, half-matches, a later pattern's match, errors of each kind, an interior
span, a window origin strictly before the span, an empty span inside a multibyte character, a
quit byte at start - 1, at the end and inside the span, a reverse give-up at an interior start
and a forward one at an interior end, both directions. Every record agrees exactly, answers
and clear counts, with no allowance. (P17.3 found 142 records, all with a give-up policy, that
agreed only once the port's capacity was lowered by 16 bytes, Rust's `stack` `Vec` at its first
capacity; P17.3b models that capacity, `stack.jsonl` below, and the allowance is gone.)

What the records pin, found by mutating the port (session 152), apart from the stack's capacity
(a wrong growth rule fails 129 to 597 records: doubling only 200, power-of-two rounding 149, an
exact fit 129, none 597): the bookkeeping `search_update`
keeps (removing it fails records), a forward `search_finish` placed before the end-of-input
transition (it fails), the prefilter's restart and in-loop consultation, and the reverse end of
input at a window origin. They do not pin a reverse `search_finish` placed after the end-of-input
transition, nor where the forward search calls `search_start` when a prefilter jumps ahead: no
record has a prefilter (the oracle has no option for one), and the sweep for the reverse case did
not make the clear fall on the end-of-input step.

#### The determinizer's stack: `stack.jsonl` (P17.3b)

The oracle's `stack` subcommand (corpus `scripts/stack-corpus.py`, `scripts/gen-golden.sh stack`)
replays sequences of the operations `epsilon_closure` applies to a `Vec<StateID>`: `p` (`push`),
`e<n>` (`extend` with `alternates[1..].iter().rev()`, `n` elements: the `TrustedLen` path, which
reserves `n`), `x` (`pop`), comma-separated, one sequence a line, and prints the capacity after
each. A record has `ops` and `caps`. 430 records: hand-written ones (the doublings from empty, one
extend from empty, extends that fit and that do not, an extend of 0, pops, an extend of more than
twice the capacity) and 400 from a fixed generator. `automata-determinize` replays each on
`Util.Determinize.Stack` and compares every capacity (4, 8, 16, ... for pushes; exactly the length
for an extend that outgrows a doubling, so 5 gives 5, 10 gives 10 and a push after it 20).

### `graphemes.jsonl` (suite `bstr-grapheme`)

Corpus: `scripts/grapheme-corpus.py`, one haystack in hex per line, built from the
reference's `grapheme_cluster_break.rs` and `EXTENDED_PICTOGRAPHIC` tables (not the port's):
every ordered pair of 15 categories (the 13 break values, Extended_Pictographic, any other),
two scalars each, all four combinations; emoji ZWJ sequences, one to five regional
indicators, Hangul syllable sequences, consonant-virama-consonant (bstr's DFA has no GB9c),
CR LF; ASCII with whitespace where `decode_grapheme`'s shortcut looks; invalid UTF-8 before,
inside and after a cluster. 869 records. The oracle links bstr with its `unicode` feature.

| Field | Meaning |
|---|---|
| `haystack` | The corpus line. |
| `ends` | The end offset of each cluster `bstr::ByteSlice::grapheme_indices` yields, in order. |

### `rank.jsonl` (suite `syntax-literal`)

No corpus: the subcommand `rank` writes `regex_syntax::hir::literal::rank` of every byte.
256 records, one per byte in order.

| Field | Meaning |
|---|---|
| `byte` | The byte, 0 to 255. |
| `rank` | Its rank (0 = rarest, 255 = most common). |

### `literal.jsonl` (suite `syntax-literal`)

Corpus: `scripts/syntax-corpus.py`, read as `syntax` reads it (the same configurations). One
record per (pattern, configuration) that parses and translates; none for an error, so the
Lean side fails on a record whose pattern does not translate. Each record holds the default
`Extractor`'s sequences (limits 10, 10, 100, 250).

| Field | Meaning |
|---|---|
| `pattern`, `config` | As in `syntax.jsonl`; the Lean side reads `config` with `SyntaxGolden.setOption`. |
| `prefix`, `suffix` | `Extractor::new().kind(Prefix)` / `kind(Suffix)` of the HIR. |
| `prefix_opt`, `suffix_opt` | The same after `optimize_for_prefix_by_preference` / `optimize_for_suffix_by_preference`. |

Each sequence is `null` when infinite, else its literals in order as `["<bytes in lower-case
hex>", <exact>]`; `[]` is the empty (finite) sequence.

### `utf16.jsonl` (suites `encoding-rs`, `encoding-rs-io`)

Corpus: `scripts/utf16-corpus.py` (the header says what it covers; seeded by its own SplitMix64,
so it is the same on every run). One line per decoder: byte order, replacement flag, the input in
hex (`-` for none) and steps `feed:room:last`. The oracle builds `new_decoder_with_bom_removal`
for the byte order and runs the steps with a cursor: step `i` gives the decoder up to `feed`
bytes of what is left of the input, a destination of `room` bytes and `last`, and the cursor
moves by the call's `read`. With the flag set it calls `decode_to_utf8`, without it
`decode_to_utf8_without_replacement`. A record ends after the call that finishes the decoder,
because encoding_rs panics on a decoder that has finished; the corpus keeps the room of a call
that follows a lone first BOM byte at 4 or more, because encoding_rs panics there too (D-029).
6,422 records, 23,589 calls. The schedules: the whole input in each room 0 to 8, 16, 4096 and
8192 (0, 4, 7, 8, 4096 and 8192 for inputs over 40 bytes); `last` with the first call; draining
with a room of 4 or 5; one byte and three bytes at a time (chunks of 7 and 33 bytes for the long
runs); every split point of inputs up to 12 bytes, and of inputs up to 52 bytes with the room
`max_utf8_buffer_length` gives (the helper of `testing.rs`); and 300 random inputs and
schedules.

| Field | Meaning |
|---|---|
| `kind` | `decode` (P11.14a, this table), or `reader` (P11.14b, below). |
| `enc` | `le` or `be`. |
| `replace` | `true`: `decode_to_utf8`; `false`: `decode_to_utf8_without_replacement`. |
| `input` | The whole input, hex (`-`: empty). |
| `calls` | One object per call that ran, in order (below). |

A call: `feed` (bytes given, after clamping to what was left), `room`, `last`, `result`
(`input_empty`, `output_full`, or `malformed:<len>:<after>` without replacement), `read`,
`written`, `had_errors` (with replacement only) and `out`, the written bytes in hex. The Lean
test replays each call with `src[start:stop]` and compares every field. `Tests/EncodingRs.lean`
also runs the three ported tests of `utf_16.rs`.

**`reader` records (P11.14b, suite `encoding-rs-io`).** The corpus lines that start with the word
`reader` (after the `decode` lines, drawn from their own seed, so the `decode` records are the
same as before): `reader<TAB>strip<TAB>sniff<TAB>buffer size<TAB>input hex<TAB>sizes`. The
oracle builds `encoding_rs_io::DecodeReaderBytesBuilder` as `SearcherBuilder::build` does
(`utf8_passthru(true)`, no encoding, `bom_override(true)`, the line's `strip_bom` and
`bom_sniffing`, `build_with_buffer` with a buffer of the line's size) over the input as an
`io::Read` of a slice (every underlying read returns what is asked, up to the end), reads it
with caller buffers of the listed sizes in turn (the list repeats) until a read returns 0, and
twice more. A record has `strip`, `sniff`, `bufsize`, `input` (hex), `sizes` and `reads`: one
`{"size": asked, "out": the bytes returned, hex}` per read. 4,439 records and 44,298 reads
(6.9 MB with the `decode` records). The inputs: every `inputs()` entry of the corpus in both byte
orders behind its byte order's BOM, the UTF-8 BOM and nothing, read at 1, 2, 3, 4 and 65,536
bytes and in a cycle (1, 2, 3, 4, 7, 100, 4096, 65536); the short ones also with the other
builder settings and with internal buffers of 4, 5 and 7 bytes; 250 random inputs, buffers and
sizes; the `late` file (the PLAN.md P11.14b text: 17,896 bytes in UTF-16, NUL at 8,303 of the
text) in both orders, in UTF-8 with and without a BOM, and UTF-16 without a BOM, and `vlate`
(131,098 bytes), at the sizes `LineBuffer` asks for on `late` (`[65536, 65521, 65520]`: the suite
measures it with a logging reader around the port's line buffer and checks a record uses it) and
at other sizes; and a run that crosses the 8 KiB buffer. The Lean test builds the port's reader
with the same settings over a `SliceReader` and compares every read's bytes.
`Tests/EncodingRsIo.lean` also runs the 23 ported tests of `util.rs` and `lib.rs`.

### Planned golden files and test data (session 80; PLAN.md Phases 14 to 16)

#### Regexes: `hybrid-regex.jsonl` (P17.4)

The `hybrid` subcommand also reads `regex` lines, from `scripts/hybrid-regex-corpus.py` (the golden
name is `hybrid-regex`: `scripts/gen-golden.sh hybrid-regex`). A line is
`regex\t<build options>\t<search>;<search>;...\t<pattern>\t<pattern>...`: one
`hybrid::regex::Regex` (two lazy DFAs, built by `Regex::builder().syntax().thompson().dfa()
.build_many()`) and a chain of searches on one `regex::Cache`. Build options are those of the walk
and search lines, and `pre`: the prefilter of the prefix literals
(`Prefilter::from_hirs_prefix` for the DFA's match kind, `all` or leftmost-first; the setter on the
whole configuration, so an explicit `specialize` stays), as the regex suite's `hybrid-prefilter`
builds it. A search is comma-separated: `anch=yes` or `anch=<n>`, `earliest`, `span=<lo>..<hi>`,
`win=<n>` (as for search lines: the oracle searches the slice `hay[n..]` and moves the offsets back;
the port searches the whole haystack with `haystackStart = n`), `hay=<hex>`, `reset`, `iter` (a
`util::iter::Searcher::try_advance` loop over `Regex::try_search` until it returns `None` or an
error, keeping the matches before an error) and `limit=<n>`. A record has `options`, `searches`,
`patterns`, `prefilter` (whether `pre` built one) and `results`: for each search `match` (`[pattern,
start, end]` or null) or, for `iter`, `matches` (and `error` when it stopped on one), and `clears`
(`[forward, reverse]` clear counts after it). A regex that does not build is `build_error`. 3,714
records, 49,176 searches, public API only (`Cache::as_parts`, `clear_count`).

The sections of the generator: every span of eight haystacks over sixteen patterns and sixteen
sets of competing patterns, unanchored and anchored, with and without window origins; the cases
where the start of a match is ambiguous (`abc|c`, `a+` in a run, `(?m)^ab` after `z`, `a|ab|abc`,
...) for each span both with and without `earliest`, in windows, and competing patterns under `-`,
`all`, `each` and both, with `anch=<n>`; iteration (`iter`) over haystacks, spans, windows and with
a limit, the empty-match rule of `Searcher`, empty matches inside a multibyte character; a prefilter
(`pre`, `pre,specialize`, `pre,all`, `pre,noclasses`) over 17 patterns (look-around in the prefix among them), and a quit byte that only the reverse search reads (the forward search jumps to the
candidate with the prefilter; the anchored reverse search reads one byte beyond the start of the
match, so `\nxfoo` stops at the `\n` and `\nxxfoo` does not); and errors in the middle of an
iteration: quit bytes after some matches, give-up policies on the smallest cache with matches
before the error, a reverse-side give-up (`cap=783,skipcheck,maxclears=0`, `(ab)+c`: the forward DFA
alone gives `match 0 7` in the same cache size), a reset between iterations, and a capacity sweep.

`automata-hybrid-regex` (`Tests/AutomataHybridRegex.lean`) runs every record's chain on one port
`Regex.Cache` and compares each outcome (a match's three numbers and its pattern, the error's kind,
byte and offset, an iteration's matches then its error) and both clear counts, and that the oracle's
`prefilter` field agrees with the port's. It counts what the records cover, with a floor for each (a
later pattern's match, empty matches, a match that starts after the span start, a nonzero span
start, a window origin before a nonzero span start, `earliest`, anchored, `reset`, `limit`, a quit or
a give-up after matches, ...). Beyond the records it has the doc examples, the checks on the reverse
DFA's configuration, the early returns, 200 fixed-seed pairs against the PikeVM, and nine
hand-written fallible fixtures whose expected values are the oracle's.

None left: P16.4 added the last planned fields to `dfa.jsonl` (above).

### Planned golden file and tests (session 149; PLAN.md Phase 17, DECISIONS.md D-031)

The lazy DFA (`hybrid/`) is checked four ways, one per task:

- `hybrid.jsonl` (suite `automata-hybrid`; `Tests/AutomataHybrid.lean`), from the subcommand
  `hybrid` fed by `scripts/hybrid-corpus.txt` (written by hand, new lines at the end, as
  `dfa-corpus.txt`), described in section 3. The oracle's regex-automata features gained
  `hybrid`, which adds no crate. Two kinds of record:
  - build records (P17.1, done in session 150): one of three outcomes per line (build, capacity
    error, Unicode word boundary error), from `DFA::byte_classes()`,
    `Config::get_minimum_cache_capacity` and the build error's `Display`, all through the
    public API;
  - walk records (P17.2, done in session 151; file `hybrid-walk.jsonl`, section 3): a build line with a direction, an anchored mode, a span and a
    haystack gives the start state's `LazyStateID` and the ID after every byte and after the
    end of input, as the derived `Debug` prints them (the raw value with its tag bits), and
    each match state's patterns; or the start error's `Display`. A window is recorded as
    the walk of the sliced haystack. A walk starts on a new cache; a line may chain a second
    haystack on the same cache, with or without `Cache::reset` between them.
  - search records (P17.3, done in session 152; file `hybrid-search.jsonl`, section 3): a build
    line with a chain of searches on one cache gives Rust's answer to each (a miss, a half-match,
    or a quit, give-up or anchored-mode error with its offset), rebased for a window.
  - Walks that clear compared in kinds only through P17.2, while the memory count lacked the
    determinizer's stack (D-031). Since P17.3b (done in session 152) every walk compares ID for
    ID, clear counts included, and the walks at the minimum capacity are exact too.
- The dense DFA as an in-tree oracle (P17.3, done in session 152; `Tests/AutomataHybridSearch.lean`):
  for the lines of `dfa-corpus.txt` both engines build, `try_search_fwd` and `try_search_rev`
  of the lazy DFA equal the dense DFA's (P16.1), result or error text, on 33 haystacks (those
  of `dfa-search-corpus.py`, more, and each line's own patterns), over every span the dense
  corpus uses, earliest and not, unanchored and anchored (the modes the dense start kind
  supports), with and without a window origin (`Input.haystackStart`), and again at the minimum
  capacity (`cap=0 skipcheck`; every compared line, and the cache cleared on 200 of them). `minimize` and `accelerate` are
  left off the dense DFA (they change its table, not its language), which makes 176 lines the
  same DFA as an earlier one: 219 distinct DFAs, 3.6 million searches. Six lines do not build
  on both sides (a size limit; a Unicode word boundary without `uwb`). Rust's
  `tests/hybrid/api.rs` and the doc examples of `hybrid/dfa.rs` and `id.rs` are ported into the
  same suite; `too_many_cache_resets_cause_quit` asserts Rust's give-up offsets (24, 2, 26,
  13), which the port gives exactly. The prefilter branches: with a prefilter from the prefix
  literals the forward search equals the search without one (41 patterns, 11 with look-around
  in the prefix), and a prefilter looking for another needle than the pattern's pins the places
  where it is consulted, with expected results traced by hand against `search.rs`.
- Regex suite engines and the regex (P17.4, done in session 153; section 2 and `hybrid-regex.jsonl`,
  section 3): the seven `hybrid-*` engines of `tests/hybrid/suite.rs`, each regex on one cache for
  all its expansions, and the suite `automata-hybrid-regex` (`Tests/AutomataHybridRegex.lean`): the
  doc examples, the reverse DFA's configuration, the two early returns of `try_search` (the
  reverse cache is untouched), 200 fixed-seed pairs against the PikeVM, fallible fixtures and 49,176
  searches against Rust (`hybrid-regex.jsonl`).
- `meta` (P17.5, done in session 156): the regex suite's `meta` engine and `automata-meta` run through
  the lazy DFA (the skip counts are Rust's and did not change). Every claim about *dispatch* is read
  from the caches, not inferred from answers (a lazy DFA that was never tried gives the PikeVM's
  answers): two test-only counters, `Hybrid.Cache.misses` (calls of `cache_next_state`, never
  cleared) and `Meta.Cache.nofail` (searches that ran on the PikeVM), and the cache's own fields.
  - `Tests/AutomataMetaHybrid.lean`, run by suite `automata-meta`: the configuration of both DFAs
    (`wrappers.rs:558-587`); the capacity boundary, which is the larger of the forward and reverse
    NFA's minimum (built at it, refused one byte below, and 0); a first search takes misses and an
    identical second one, on the cache the first returned, takes none; a successful clear, a natural
    give-up and a quit, each at the engine and through `Core`; the fallbacks for `search`,
    `search_half`, `is_match` and `search_slots` after a forward failure (a quit before the search
    starts, a quit in the scan, a forced give-up) and after a reverse failure that follows a forward
    success (a natural one: `\Bfoo\b` on `éxfoo`, where the prefilter takes the forward search past
    bytes the reverse one reads; and a forced one: `poison` fills the reverse cache), on windows
    whose answer changes if the haystack is sliced or the window origin is lost (`\B` after `é`,
    `^` at a window start), with the cache the PikeVM ran on being the one the lazy DFA left;
    half searches and `is_match` leave the reverse cache as it was; the four outcomes of
    `try_search_mayfail` in `search_slots` (match, miss, retryable failure, no engine), with
    competing patterns; and 330 fixed-seed (patterns, haystack, window) pairs run with hybrid on,
    off, at the smallest capacity and at 0 (`randomPairs` prints the coverage and asserts floors:
    quit pairs on non-ASCII haystacks, windows, several patterns, empty matches, no match, explicit
    groups, the smallest capacity building and falling back).
  - `Tests/SearchWorkerLazy.lean`, run by suite `search-worker`: the real worker and `RegexMatcher`
    search 60 short files with `--column` (a sink that searches) at a large and at a small
    `--dfa-size-limit`, and print, per file and per cache (searcher or sink, forward or reverse,
    main or candidate regex), states, transitions, clears and `memoryUsage`. The copy check is by
    object identity (`ptrAddrUnsafe`): a table that took new transitions in a file that added no
    state and cleared nothing must be the same array afterwards, or a shared table was copied.
    The check was shown to catch a copy (mutation `copy-held`, PROGRESS.md session 156). It cannot
    see a copy that comes with growth (a pushed array may move anyway). The candidate regex of every
    pattern that has one is a `Pre` (no lazy DFA): its rows read `-`. The same file derives the
    boundary of the CLI cases from `HiArgs`' own matcher and checks that `later-dfa.sh` holds the
    numbers.
  - `testdata/diff/later-dfa.sh` and the fixture `testdata/fixtures/dfa/` (`ab.txt`, 400 lines of
    runs of `ab` or `cd` with `Error` after most; `uni.txt`, 18 lines with non-ASCII words):
    `--dfa-size-limit` below the minimum, at it and a little above it (where the caches clear), and
    `-w` on a file that is not ASCII.
  - `scripts/rss-growth.sh`: peak RSS and wall time of the real binary over thousands of short files
    at several limits, with every output compared with the PikeVM-only run's. Not a test.
  - The differential tests must pass with no case changed, and `scripts/bench.sh` is the acceptance
    for speed (section 6), with the rule "no case more than 10% slower" beside the targets.
- The matcher's cache (P17.6a, P17.6b; PR-12): a counting matcher, whose cache is the number
  of searches made on it, shows that every function built on `Matcher`, each search path of
  the searcher (fast, slow, multi-line), a printer sink and the search worker hand the cache
  on and give it back. No output changes, so the differential tests are the other check.
  P17.6b (session 155): suite `searcher-cache` (`Tests/SearcherCache.lean`) runs the counting
  matcher through every path of both entry points and the three sinks, counts worked out by hand
  in the comments, and a second matcher whose cache notices when a search is handed one that
  someone else holds (`isExclusiveUnsafe`; its searches update the cache, as the real matcher's
  do: a cache that is only read is borrowed and never copied). Suite `search-worker`
  (`Tests/SearchWorker.lean`) runs the concrete `SearchWorker` with its `RegexMatcher` on real
  files: the caches pass from file to file by object identity, have one owner at the start of
  each search, and survive a read error injected through `Core.main`'s `step` argument.
  Both use unsafe probes (`ptrAddrUnsafe`, `isExclusiveUnsafe`; tests are outside the pure core),
  and both had to defeat the compiler (a pure probe called twice is one call; two `newCache`
  calls with one argument are one object: `@[never_extract]`, or probes in `BaseIO`).

### Done in sessions 111 and 112 (PLAN.md P11.14a, P11.14b)

- `utf16.jsonl` (suites `encoding-rs`, `encoding-rs-io`), from the subcommand `utf16` fed by
  `scripts/utf16-corpus.py`: `decode` records (P11.14a) and `reader` records (P11.14b),
  documented above. The oracle depends on `reference/encoding_rs-0.8.35` and
  `reference/encoding_rs_io-0.1.7`, with `cfg-if-1.0.4` patched in, all fetched by
  `scripts/fetch-reference.sh` (D-002 as amended), so it still builds offline (`Cargo.lock`
  gained `cfg-if` and `encoding_rs` in P11.14a, `encoding_rs_io` in P11.14b).

The oracle's regex-automata features grow with them: `dfa-search` (P15.3, done), `dfa-build`
(P16.1, done). Neither adds a crate (built offline against `reference/` in session 80).

`testdata/dfa/` (P15.3, done, by `scripts/gen-dfa-testdata.sh`) holds copies of files from
`reference/bstr-1.13.0/src/unicode/fsm/`: sparse DFAs to read and search
(`grapheme_break_fwd`, little- and big-endian; `grapheme_break_rev`; `simple_word_fwd`), and
three dense ones that P16.4 must rebuild byte for byte (`whitespace_anchored_fwd`,
`whitespace_anchored_rev`, `regional_indicator_rev`; DECISIONS.md D-024). They are binary
and never edited.

## 4. Differential tests against rg

### Running

```
lake build
scripts/difftest.sh                                  # every file in testdata/diff/
scripts/difftest.sh testdata/diff/core-*.sh          # some files
scripts/difftest.sh -v testdata/diff/core-search.sh  # also show stdout diffs
```

Exit code 0 means every case passed, 1 means some failed, 2 means the harness could not run.
The last line is `difftest: P passed, F failed`. Each failure prints one line: the case file
and line, the arguments, and what differed.

A case passes only if both binaries really ran. If a case cannot be set up (the directory of
`t_in` or the file of `t_stdin` is missing), the script stops with exit code 2 and names the
case file and line. The output files of one case are deleted before the next runs, so a
case can never be compared with an earlier case's output (P10R.1).

`RG` and `LEANGREP` are resolved to absolute paths once, from the directory the script was
started in, before any case changes directory; so `RG=SRC/reference/target/release/rg` works
for `t_in` and every other mode. If `env` cannot start either binary (exit 126 or 127: not
found, not executable, or a missing interpreter or loader), the script stops with exit code 2,
even when both sides failed alike. A binary that starts and exits 2 (rg's error status) is a
normal result and is compared (P12R.1a).

A set-up helper that fails (`fixture`'s copy, `_gitignore` rename or `.git/`, `scratch`,
`file`, `filef`, or `file` before any `fixture` or `scratch`) stops the whole run with exit
code 2 and a line `difftest: FILE:LINE: set-up failed: OPERATION`, before the next case runs;
so does a failure to create the script's temporary directory (P12R.1b). Set-up a case file
does by hand (`mkdir`, `ln -s`, `chmod`, `printf` into `$dir`) is not checked.

With no case file named, `scripts/difftest.sh` first runs `scripts/difftest-selftest.sh`, the
harness's own regressions, and stops with exit code 2 if it fails. The self-test runs the
harness on small case files of its own: relative symlinks as `RG` and `LEANGREP` (the
documented oracle path above among them) with a search whose output it checks, a missing
binary, a missing interpreter, both sides failing to start alike, a real stdout mismatch
(exit 1), a valid fixture whose `.gitignore` rules must apply (through a symlink to the
script in a fake root with fixtures of its own), and one failing case per set-up operation,
each of which must exit 2 without reaching the case's next line or starting a search, and
the live pipes of `t_live` (a search that must print what came in two writes; a stand-in that
reads all of stdin before searching, which must fail as `LEANGREP` and stop the run with exit 2
as `RG`; mode `early`: a stand-in that holds its output until it exits), and the stdin kinds of `t_fifo`, `t_socket` and `t_tty`. Its last line is
`difftest-selftest: P passed, F failed`. Add a check there when the harness changes.

### What is compared

For each case both binaries run in the same directory with the same arguments:

- **stdout** must be identical byte for byte;
- the **exit code** must be identical;
- **stderr** must be empty for both or non-empty for both. The text is not compared
  (DECISIONS.md D-015).

Two run modes change what stdout is:

- `t_full`: stdout is `/dev/full`, where every write fails with "no space left on device".
  There is no stdout to compare, only the exit code and stderr.
- `t_head N`: stdout is a pipe to `head -n N`, which closes the pipe after N lines. The
  stdout compared is head's output, and the exit code is the binary's, not head's. Neither
  binary depends on the `SIGPIPE` setting it inherits (both ignore the signal and see the
  failed write; checked with `env --default-signal=PIPE` and `--ignore-signal=PIPE`), so
  the harness does not set it.

### How the runs are made repeatable

- **Oracle version.** The script refuses to run unless the oracle is ripgrep 15.2.0. When `RG`
  is not set it uses the pinned build, `SRC/reference/target/release/rg`, if it exists, and
  otherwise the rg on `PATH`. If that one is another version, build the pinned one (from the
  repository root; `SRC/scripts/fetch-reference.sh` first if `SRC/reference` is missing):
  `cargo build --release --locked --manifest-path SRC/reference/ripgrep/Cargo.toml --target-dir SRC/reference/target`,
  and run the script again. The refusal prints these steps with absolute paths.
- **Injected flags.** `-j1 --no-mmap` is put in front of every argument list, for both
  binaries (DECISIONS.md D-009). With `-j1` rg lists files in the order the OS returns
  directory entries, which the port must reproduce; both run on the same directory, so the
  order is the same for both.
- **Environment.** Both run under `env -i` with `HOME` set to an empty temporary directory and
  `PATH=/usr/bin:/bin`. So there is no `RIPGREP_CONFIG_PATH`, no user git configuration and
  no global gitignore.
- **stdin** is `/dev/null` unless the case uses `t_stdin` (a file), `t_closed` (closed, as
  after `<&-`) or `t_live` (an anonymous pipe the script writes, below). With `/dev/null` rg searches the current directory rather than stdin, and so
  must the port (D-014).
- **Fresh directories.** Each `fixture` or `scratch` call makes a new directory under a
  temporary root, which is deleted at exit.
- **Access times** (session 102, D-027; session 499). Both binaries run in the same directory,
  one after the other, so the first binary's reads could change what `--sort accessed` sees for
  the second. A case that sorts by access time sets each atime to a distinct future date
  (`touch -a -d 2099-01-0N FILE`), and sets it again right before each binary runs
  (`before_each=FUNC`). The future date alone holds on a `relatime` mount, where a read moves an
  atime only if it is not later than the mtime and ctime or is a day old. It does not hold on a
  `strictatime` mount, where every read moves the atime to now: there rg's reads reordered the
  files for leangrep (4 failures, `later-walk.sh` and `rgtest-misc.sh`). Both pass on `noatime`,
  `relatime`, `strictatime` and either with `lazytime` (checked on tmpfs in a user namespace).

### What the harness cannot see

- **Terminal behaviour.** stdout is a terminal only in `t_pty` cases (A-102), a few in
  `core-edge.sh`; otherwise rg's terminal defaults (heading, line numbers, colour) are covered
  by the unit checks of task P9.4.
- **Directory order.** Exact comparison relies on the port listing a directory in the same
  order as rg does with `-j1`, which is the order the OS returns entries. Checked during
  planning: `System.FilePath.readDir` on Lean v4.35.0 returned the 18 regular files of the
  fixture root in exactly the order of `rg -j1 --files --hidden --no-ignore --max-depth 1`
  (on tmpfs). Task P8.5 must keep that order and must not sort.

### Case files

A case file is a bash script in `testdata/diff/`, sourced by `scripts/difftest.sh`. It calls:

| Command | Effect |
|---|---|
| `fixture NAME` | Work in a fresh copy of `testdata/fixtures/NAME`. Every file named `_gitignore` is renamed `.gitignore`, and an empty `.git/` directory is added. |
| `scratch` | Work in a fresh empty directory, with no `.git/`. |
| `file PATH TEXT` | Create `PATH` there containing `TEXT` exactly. |
| `filef PATH FORMAT` | The same, but `FORMAT` goes through `printf %b`, so `\0`, `\xHH`, `\n` work. Use it for NUL bytes, which bash strings cannot hold. |
| `t ARGS...` | Run both binaries with `ARGS` and compare. |
| `t_stdin FILE ARGS...` | The same, with stdin read from `FILE` (relative to the work directory). |
| `t_in DIR ARGS...` | Like `t`, but run inside `DIR` (relative to the work directory). |
| `t_env K=V ARGS...` | Like `t`, with one more variable in the otherwise empty environment. |
| `t_full ARGS...` | Like `t`, with stdout to `/dev/full`. Compares the exit code and stderr only. |
| `t_head N ARGS...` | Like `t`, with stdout piped to `head -n N`. Compares head's output, the binary's exit code and stderr. |
| `t_closed ARGS...` | Like `t`, with stdin closed instead of `/dev/null`. |
| `t_pty ARGS...` | Like `t`, with stdin, stdout and stderr one terminal made as GNOME Terminal (VTE) makes it: `TIOCGPTPEER` with `O_CLOEXEC`, so `/proc/self/fdinfo` shows that flag on inherited descriptors (A-102). What the terminal received (stdout and stderr, with its `\r\n`) is the stdout compared. Needs `python3`. |
| `before_each=FUNC` | A variable, not a command: the case file's function `FUNC` runs right before each binary, in every following case of that file until `before_each=` (each case file starts with it unset). For state the first binary's run may change, such as access times (section 4, "Access times"). |
| `t_timed ARGS...` | Like `t`, but both stdouts go through one normaliser (`normalise` in the script, a `sed`) before they are compared. It replaces only the numbers of the two `--stats` lines `… seconds spent searching` and `… seconds total`, and the `secs`, `nanos` and `human` values of JSON duration objects, in both key orders (DECISIONS.md D-025); every other byte, such as `bytes printed` and the shape of each line, is still compared exactly. For every case with `--stats` or `--json`. Checked as P10R.1 checked the harness: with `LEANGREP` set to rg, `later-stats.sh` and the rgtest files pass three runs in a row, and a wrapper that appends a character to the `bytes searched` line fails 106 of its 112 cases. |
| `t_stdin_timed FILE ARGS...` | `t_timed` with stdin read from `FILE`, as `t_stdin`. |
| `t_live MODE CHUNK... -- ARGS...` | Like `t`, with stdin an anonymous pipe whose write end only the script holds (P12R.2a). It writes each `CHUNK` (`printf %b`) with a 50 ms pause between them. `close` then closes the pipe; `open` keeps it open and requires each binary to exit first: rg not doing so is a harness error (exit 2), leangrep not doing so a failure. Each run is bounded by `timeout 10`; stdout is a file. Mode `early` (P12R.2c) writes the chunks, then waits up to 5 s for the first line of output while the pipe is still open, keeps that line, closes the pipe, and requires it to be the same for both binaries (rg printing none is exit 2); `--line-buffered` makes rg print it at once. For `--json` and `--stats` set `timed=1` before the case, as `core-stdin-live.sh` does. The pause only makes a split likelier: choose cases whose output does not depend on how the kernel joins the writes (or say why it is safe, as `core-stdin-live.sh` does). P12R.2d reuses it. |
| `t_fifo DATA ARGS...`, `t_socket DATA ARGS...`, `t_tty ARGS...` | Like `t`, with stdin a named FIFO filled by a background writer with `DATA` (`printf %b`), one end of a socket pair holding `DATA` (already closed at the other end), or a pty slave (P12R.2b). The socket and the pty are made by a `python3 -I` wrapper that `exec`s the command, since bash has neither. They decide whether `is_readable_stdin` searches stdin or `./`. |

Anything else bash offers (`mkdir`, `ln -s`, variables) may be used between those calls; the
work directory is `$dir`.

Conventions:

- One feature per file, named for it. `core-*.sh` hold core-tier cases and must all pass at
  task P9.5. `later.sh` held cases for later-tier flags until P11.9a moved the last one into
  `later-walk.sh` and deleted it; a Phase 11 task puts its cases in `later-<feature>.sh`. `rgtest-<file>.sh` hold ported ripgrep tests (section 5).
- A PLAN.md "done when" line names whole files. So never put a case that needs an unsupported
  flag into a file that an earlier task requires to pass.
- Put a comment at the top of each file saying what it covers.
- A case that fails for a reason outside our scope does not belong in a case file. Record it in
  the divergence table below instead.

Current files: `core-search.sh` (18 cases), `core-walk.sh` (17), `core-binary.sh` (9),
`core-edge.sh` (30), `later-walk.sh` (179 at P11.9a; it holds the `-L` case `later.sh` had), `later-color.sh` (107 at P11.2), `later-replace.sh` (39 at P11.3), `later-printer.sh` (81 at P11.4b), `later-search.sh` (110 at P11.5), `later-multiline.sh` (162 at P11.7), `later-stats.sh` (112 at P11.8a), `later-json.sh` (100 at P11.8b), `later-filter.sh` (115 at P11.10), `later-patterns.sh` (91 at P11.11a), `later-config.sh` (83 at P11.11b), `later-diagnostics.sh` (103 at P11.12), `rgtest-multiline.sh` (8 at P11.7), `rgtest-json.sh` (10 commands from 8 tests after P11.15d), `rgtest-misc.sh` (86 commands after P11.10), `later-sweep.sh` (163 at P11.13), `rgtest-feature.sh` (101 after P11.14b), `later-utf16.sh` (87 at P11.14b), `rgtest-regression.sh` (177 after P11.15c: `r210`'s command), `rgtest-binary.sh` (24 at P11.9a, 4 of them from its test), `later-inner.sh` (29 at P12.6), `needles.sh` (31 at P13.1: needle sets for the multi-needle prefilter, long needles from 65 bytes, prefixes of each other, short windows, matches at the buffer's edges; 58 at P18.4a, with sets of 70, 71 and 130 needles), `classes.sh` (13 at P13.16: rg 15.2.0 negates a Unicode class wrongly when one range ends at U+D7FF and the next starts at U+E000, and the port keeps that; A-25), `globsets.sh` (32 at P13.20: ignore rules and `-g` globs that `GlobSet` answers with the three strategies that are not Rust's, a basename prefix, a basename suffix and a literal at a component start, each beside the rules that must win or lose against it; A-25). Each count is what the file held when its
task finished; `scripts/difftest.sh` prints the current total (2,562 passed, 0 failed after the merge of P11.14 and P11.15; 2,473 at P11.15d and 2,103 at P11.14b, each on its own track; 2,014 at P11.13). `later-nonutf8.sh` is 457 cases at P11.15d (232 at P11.15c).

Planned in session 110 and all built: `later-utf16.sh` (P11.14b, 87 cases), `later-nonutf8.sh`
(P11.15a, P11.15c, P11.15d: 15, 30, then 45 cases planned; it holds 457 at the end), and the suites `encoding-rs` (P11.14a),
`encoding-rs-io` (P11.14b) and `os` (P11.15a, P11.15b). A case file that needs a big UTF-16 file
builds it in a loop and converts it with `iconv -f UTF-8 -t UTF-16LE` after `printf '\xff\xfe'`;
a file name or argument that is not UTF-8 is written `"$(printf 'foo\377bar')"`.

P11.15a (session 113) made `later-nonutf8.sh` (82 cases: every argument is run on rg first; a
byte that is not UTF-8 is written `$'...\377'`) and the suite `os` (111 checks; the 16,843,009
byte strings of up to 3 bytes are one check). P11.15c and P11.15d add cases to the file: the
files they need exist only under names that are not UTF-8. A path that is not UTF-8 in a command
is `$'a\377b'`; the names that sort differently as bytes and as escaped strings (`x\200` below
`xé`, `x<U+10FFFF>` below `x\377`) are what the order cases are made of.

P11.15c (session 115) added 150 cases (232) and took `os` to 224 checks. The cases give files and
directories whose names are not UTF-8 (`$'foo\377bar'`, `$'d\200'`) or hold U+10FFFF as paths,
run on rg first, for the printers (`-H`, `--files`, `-l`, `-c`, `--json`, `--vimgrep`, `--color
always`, `--null`, `--heading`, ...), `-f`, `--ignore-file`, `RIPGREP_CONFIG_PATH`, `--sort
modified`, links as roots, and directories as roots. Two lessons: a command's output can hide a
test that proves nothing, so the harness was run with an `RG` wrapper that logs each rg
invocation's exit code and output size (every new case printed output, except three that must
not); and `--json`, `--stats` need `t_timed` (the elapsed times differ between runs). A case
that passed with the binary of the task before was either a control or an accident: a file
`pat\377`'s escape is the same string as the valid name `pat` plus U+10FFFF, which the old
code opened, so `-f pat\377 -c h` agreed by chance until `h` held a second `world`. The walker
cases give explicit paths only: a name that is not UTF-8 found by the walker in a directory read
by Lean's `readDir` is P11.15d's, except a valid name with U+10FFFF (a section of the file
guards it: its first version broke it, see PROGRESS.md session 115). The suites `os`, `walk`, `walkdir`, `cli-pattern`,
`flags-config`, `searcher-mod`, `glob`, `printer-util` and `printer-json` each have checks for a path that
is not UTF-8 (on `Tests/Os.lean`'s fixture, `Tests.Os.withFixture`); each was seen to fail with
the change undone.

P11.15b (session 114) took the suite `os` to 194 checks: the file functions of `Os.IO` (listing,
opening, both metadata, `realPath`, over the C shim) on a temporary directory that `/bin/sh` fills
(`foo\xffbar`, `d\x80`, a link to it, a file named U+10FFFF, a directory of 1,000 files), with
the standard library as the oracle wherever it can read the name, and `rm -rf` to remove it
(`removeDirAll` cannot unlink those names). It leaves no row of the status table changed. Two
checks worth copying: a descriptor leak is found by counting `/proc/self/fd`, not by opening more
files than the limit (the limit is 524,288 on some machines); and `DT_UNKNOWN`'s `fstatat`
fallback, which no common file system reaches, was checked by forcing it for every entry and
running the suite unchanged.

P11.15d (session 116) added 225 cases to `later-nonutf8.sh` (457: ten walk the directory that holds
`d\200`, 215 are the section "P11.15d", the last nine a linked worktree) and ported `notutf8` (`rgtest-json.sh`, before
`notutf8_file`). The section runs, on rg first through the `RG` wrapper that logs each invocation's
exit code and output size, the walk of the plan (`ok`, `foo\377bar`, `sub/a\200.txt`) with every
printer and filter, names that sort differently as bytes and as escaped strings (`--sort path`,
`--sortr path`, `--files`, as files and as directories), ignore files that name such files
(`.gitignore`, `.ignore`, `.rgignore`, `--ignore-file`, `.git/info/exclude`, a global one, one in a
directory that is not UTF-8), `-L` through links and a loop, `--max-filesize`, a directory that
cannot be read, a name with U+10FFFF, the environment and git configuration paths (`HOME`,
`XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM`, `core.excludesFile` with `~`), and a
working directory with such a name, and a linked worktree whose git directory is named with U+10FFFF
or a byte that is not UTF-8. Of the 225 cases, 214 exit 0 with output, 10 exit 2 on purpose
(a link loop, an unreadable directory: the harness compares whether stderr is empty, not its
text, and the rest of the walk is still printed) and one is a control that prints nothing and
exits 1 (`--max-filesize 1 --files`). The `os` suite went to 270 checks (`Os.cmp`, `parseDirEntries`,
`resolveEntries`, `readDirEntries`, `currentDirOs`), `walkdir` to 233, `flags-hiargs` to 219 (also
`SortMode.supported` with an executable at a path that is not UTF-8: a binary installed at such a
path could not `--sort modified`; no case file can cover it, the harness always runs `$LEANGREP`) and
`ignore-dir` to 150 (`expand_tilde`, `parse_excludes_file`, a linked worktree's `gitdir:`). Checks
that the tests test: with the binary of the task before, 200 of the 457 cases fail (the old binary
reports an error entry for the name, or ignores a pattern, or looks for the byte 0xFF); with the walker's sort on `String`'s `compare`, 8 cases
and one `walkdir` check fail, and with `pathCmp`'s, 8 cases and 4 `flags-hiargs` checks; with
every entry forced down the `DT_UNKNOWN` path (the shim reports kind 4 for all of them) the suites
`os`, `walk` and `walkdir` and all 2,464 cases of that run pass, as they should. One test needed a change for
that: it counted the descriptors in `/proc/self/fd` with `readDir`, and an entry whose `d_type` is
unknown is `lstat`ed after the listing has closed its own descriptor, so `readDir` failed on the
vanished entry (an error of that entry, which is right); it uses `readDirEntries` now.

The files and suites planned in session 102 all exist: `later-walk.sh`, `later-filter.sh`,
`later-patterns.sh`, `later-config.sh`, `later-diagnostics.sh`, `later-sweep.sh`, and the suites
`walkdir` (P11.9b), `cli-pattern` (P11.11a), `flags-config` (P11.11b), `flags-parse` (P11.12).

How P11.13 checked `later-sweep.sh` (the checks of P10R.1, as `later-config.sh` did): with `LEANGREP`
set to rg itself, all 163 cases pass, three runs in a row; and a wrapper that drops one flag before
running `leangrep` fails cases for every flag it combines: ignoring the configuration file, 45;
`-L`, 31; `--no-messages`, 12; `--no-ignore-messages`, 9; `--sort`/`--sortr`, 75;
`--no-require-git`, 6; `--max-filesize`, 7; `--ignore-file`, 24; `-f`, 33; `--iglob`, 8;
`--type-add`, 7; `--debug`/`--trace`, 25 (the empty-stderr check). The harness runs both binaries
in an empty environment, so such a wrapper has its mutation written into its own file.

### The fixture tree: `testdata/fixtures/tree/`

| Path | Purpose |
|---|---|
| `_gitignore` (becomes `.gitignore`) | `*.log`, `!keep.log`, `/build/` (anchored), `ignored_dir/` (directory only), a comment, a blank line, `*.bak`. |
| `src/_gitignore` | Nested: ignores `generated.rs`; `!important.log` re-includes a file the parent ignores. |
| `src/deep/nested/_gitignore` | Nested again: `/local-only.txt` (anchored), `*.rs`, `!keep.rs`. |
| `.ignore` | rg's own ignore file: `*.tmp`. |
| `debug.log`, `keep.log`, `old.bak`, `scratch.tmp`, `build/output.txt`, `ignored_dir/file.txt`, `docs/build/notes.txt` | Ignored or re-included by the rules above. `docs/build/` is not ignored, because `/build/` is anchored. |
| `src/generated.rs`, `src/important.log`, `src/deep/nested/{local-only.txt,skip.rs,keep.rs}` | The same for the nested rules. |
| `.hidden.txt`, `.hiddendir/inner.txt` | Hidden file and hidden directory. |
| `binary.bin` | NUL bytes before the first match. |
| `binary-after-match.dat` | A matching line, then NUL bytes. |
| `empty.txt` | Zero bytes. |
| `blank-lines.txt` | Three empty lines. |
| `no-trailing-newline.txt` | Last line matches and has no newline. |
| `crlf.txt` | CRLF line endings. |
| `unicode.txt` | Accented Latin, Greek in both cases, `ß`, CJK, an emoji, a combining accent next to its precomposed form, the Kelvin sign and long s (both case-fold to ASCII letters). |
| `invalid-utf8.txt` | Lines with `\xFF\xFE`, a truncated three-byte sequence, and a Latin-1 byte. |
| `long-line.txt` | One line of about 900 bytes and one short line. |
| `dir with space/file name.txt`, `ünï-näme.txt` | Paths with spaces and non-ASCII names. |
| `link-to-readme`, `link-to-src` | Symlinks to a file and to a directory. |
| `src/deep/loop` | Symlink to `..`: a loop once symlinks are followed. |
| `README.md`, `src/main.rs`, `src/lib.rs` | Ordinary text. `README.md` has `needle`, `Needle` and `NEEDLE`. |

The word `needle` occurs in almost every file, so `rg needle` exercises all of them.

Rules for fixtures:

- A fixture `.gitignore` must be committed as `_gitignore`. A real `.gitignore` inside the
  repository would make git ignore the fixture files themselves.
- `.gitattributes` marks `testdata/fixtures/**` as `-text`, so git never converts line endings.
- Do not change existing fixture files: cases depend on their bytes. Add new files, or a new
  fixture directory next to `tree/`.
- `testdata/fixtures/dfa/` (P17.5) is a second fixture directory, for `later-dfa.sh`: `ab.txt` (400
  lines, made once with a fixed seed) and `uni.txt` (non-ASCII words next to `foo`).
- `testdata/rgtest-data/sherlock-nul.txt` (ripgrep's `tests/data/sherlock-nul.txt`, 90 KB with
  a NUL byte after the first 64 KB buffer) is the haystack of `rgtest-binary.sh` (P10.6).

## 5. Porting ripgrep's integration tests

`reference/ripgrep/tests/` has 333 `rgtest!` cases: `misc.rs` 95, `feature.rs` 82,
`regression.rs` 110, `binary.rs` 29, `json.rs` 9, `multiline.rs` 8. Each creates a few files
in a fresh directory, runs rg, and compares stdout with a string in the test.

**Method.** Port the setup and the command line, not the expected string: real rg is the
oracle, so the case checks more than the Rust test did (exit code and stderr presence too).
`testdata/diff/rgtest-misc.sh` shows the format. For each `rgtest!`:

1. Write `# rgtest!(name)`, then `scratch`.
2. Translate the setup:

   | Rust | Case file |
   |---|---|
   | `dir.create("a/b", "text")` | `file a/b 'text'` |
   | `dir.create_bytes("f", b"a\x00b")` | `filef f 'a\x00b'` |
   | `dir.create_dir("d")` | `mkdir -p "$dir/d"` |
   | `dir.create_size("f", n)` | `truncate -s n "$dir/f"` |
   | `dir.link_dir("a", "b")`, `dir.link_file("a", "b")` | `ln -s "$dir/a" "$dir/b"` |
   | `dir.create(".gitignore", ..)` | `file .gitignore '..'` (fine here: the directory is outside the repository) |
   | `dir.create_dir(".git")` | `mkdir "$dir/.git"` |
   | `SHERLOCK` (from `tests/hay.rs`) | the `$SHERLOCK` variable defined at the top of the case file |

3. Translate each command into one `t` line with the same arguments in the same order.
   `cmd.pipe(input)` becomes a `file` plus `t_stdin`. `cmd.current_dir("d")` becomes
   `t_in d ARGS...` (added in P10.2: like `t`, run inside `$dir/d`). `cmd.env("K", v)` becomes
   `t_env K=v ARGS...` (added in P10.5: like `t`, with one more variable in the empty
   environment).
4. Leave out `--path-separator /`, which the Rust harness adds for Windows.
5. Rust tests that sort output with `sort_lines` do so because rg is multi-threaded there.
   With `-j1` the order is fixed, so no sorting is needed.
6. Tests that only run with PCRE2 (`if dir.is_pcre2()`), or that test Windows, are not ported.
7. A test whose command uses a later-tier or skip-tier flag is not ported in Phase 10. Mark it
   in the table below; Phase 11 ports it with the feature.
8. If a ported case fails and the cause is a recorded decision (D-008, D-014, D-015, D-017),
   remove the case from the file and add a row to the divergence table. Otherwise fix the port.
9. A test that passes `-j2` and prints the matches of several files is ported without `-j2`:
   rg's order of those files then changes from run to run, and the harness's `-j1` fixes it.
   Keep `-j2` when the output does not depend on the order (only statistics, a count).
   (Session 96, D-025: `f411_parallel_search_stats` and `f411_parallel_quiet_search_stats`,
   ported in P11.8a.)
10. A test with one command that needs a flag of a later task is ported without that
   command, and the later task's line in PLAN.md names it (`f740_passthru`'s `-f` command,
   P11.5 and P11.11a).
11. A test that searches files sorted by access time (`sort_accessed`, `sortr_accessed`)
   also sets each atime to a future date with `touch -a -d`, and says so in a comment
   (section 4, "Access times"; session 102, D-027). One that only lists them
   (`f2361_sort_nested_files`, `--files`) reads no file and needs nothing.

**Order.** `misc.rs` first (basic behaviour), then `feature.rs`, `regression.rs`, `binary.rs`
(tasks P10.1 to P10.6); `multiline.rs` and `json.rs` with their features (P11.7, P11.8b); the
walker, filter, input and configuration tests with P11.9a to P11.11b; the sweep P11.13
ported four that run, the tests that need flags of two tasks, P11.14b the two that need UTF-16
transcoding, and P11.15c and P11.15d the two that need a file name that is not valid UTF-8 (below;
PLAN.md, session 110).

### Status

Update at the end of every Phase 10 and Phase 11 task. Every `rgtest!` must end up in exactly
one column. Final state after P11.14b (session 112): session 109's script counted the `rgtest!`
names of `reference/ripgrep/tests/*.rs` (multi-line declarations included) against the
`# rgtest!(name)` markers of `testdata/diff/rgtest-*.sh` and the lists below: 333 tests, 295 ported
and passing, 4 waiting (P11.14b, P11.15c, P11.15d), 34 not applicable; none missing, none twice.
P11.14b (session 112) ported `f1_utf16_auto` and `f1207_auto_encoding` (the markers: 74 in
`rgtest-feature.sh`, 297 in all, on its own track), P11.15c (session 115) ported `r210` and P11.15d
(session 116) `notutf8`. After the merge: 333 tests, 299 ported and passing, 0 waiting, 34 not
applicable; none missing, none twice. P11.17 (session 131) ported `r428_color_context_path`: 333 tests, 300 ported
and passing, 0 waiting, 33 not applicable.

| File | Total | Ported and passing | Waiting for a later-tier flag | Not applicable |
|---|---|---|---|---|
| `misc.rs` | 95 | 84 (P10.1, P10.2; 4 in P11.3, 4 in P11.4a, 4 in P11.5, 10 in P11.9a, 6 in P11.10) | 0 | 11 |
| `feature.rs` | 82 | 74 (P10.3; 20 in P11.4a, 4 in P11.4b, 8 in P11.5, 5 in P11.7, 4 in P11.8a, 2 in P11.11b, 3 in P11.9a, 3 in P11.10, 2 in P11.11a, 4 in P11.13, 2 in P11.14b) | 0 | 8 |
| `regression.rs` | 110 | 105 (P10.4, P10.5; 2 in P11.2, 3 in P11.3, 1 in P11.4a, 4 in P11.5, 7 in P11.7, 1 in P11.8a, 5 in P11.9a, 3 in P11.10, 6 in P11.11a, 1 in P11.15c, 1 in P11.17) | 0 | 5 |
| `binary.rs` | 29 | 21 (P10.6, 1 in P11.9a) | 0 | 8 |
| `multiline.rs` | 8 | 8 (P11.7) | 0 | 0 |
| `json.rs` | 9 | 8 (P11.8b; 1 in P11.15d) | 0 | 1 |

Waiting, by file. The tests that needed a later-tier flag were ported with the Phase 11 task for
that flag (P11.9a to P11.13); the last four needed a feature that is not a flag. P11.14b ported
`f1_utf16_auto` and `f1207_auto_encoding` (UTF-16 BOM transcoding; neither passes `--encoding`,
DECISIONS.md D-028), P11.15c `r210` and P11.15d `notutf8`. Nothing waits.

DECISIONS.md Q-16 was answered as A-18 (the C shim, and an escape inside `String` paths), so
`r210` and `notutf8` needed the shim: `r210` is ported (P11.15c, session 115: the `regression.rs`
row), `notutf8` is ported (P11.15d, session 116: the `json.rs` row). P11.15a and P11.15b changed no
row.

By task (planned in session 102, done in sessions 103 to 109): P11.9a 19 (`misc.rs` 10,
`feature.rs` 3, `regression.rs` 5, `binary.rs` 1), P11.10 12, P11.11a 8 (`feature.rs` 2,
`regression.rs` 6, and `f740_passthru`'s `-f` command), P11.11b 2 (`feature.rs`), P11.13 4
(`feature.rs`: `f1138_no_ignore_dot`, `f1414_no_require_git`, `f1420_no_ignore_exclude`,
`f1466_no_ignore_files`, 14 commands), P11.14b 2 (`feature.rs`: `f1_utf16_auto`,
`f1207_auto_encoding`). Nothing waits (`r210` of P11.15c and `notutf8` of P11.15d are ported).

Not applicable (skip-tier flags in SCOPE.md, PCRE2-only or 32-bit-only tests):

- `misc.rs`: `preprocessing`, `preprocessing_glob` (`--pre`); `compressed_gzip`,
  `compressed_bzip2`, `compressed_xz`, `compressed_lz4`, `compressed_lzma`,
  `compressed_brotli`, `compressed_zstd`, `compressed_uncompress`, `compressed_failing_gzip`
  (`-z`).
- `feature.rs`: `f1_sjis`, `f1_utf16_explicit`, `f1_eucjp`, `f1_unknown_encoding`,
  `f1_replacement_encoding`, `f1207_ignore_encoding` (`-E`/`--encoding`, skip tier);
  `f1155_auto_hybrid_regex` (runs only with PCRE2); `f362_u64_to_narrow_usize_overflow` (built
  only for 32-bit targets).
- `regression.rs`: `r1401_look_ahead_only_matching_1`, `r1401_look_ahead_only_matching_2`,
  `r1412_look_behind_no_replacement`, `r1573`, `r3139_multiline_lookahead_files_with_matches`
  (run only with PCRE2).
- `json.rs`: `r1412_look_behind_match_missing` (runs only with PCRE2; session 96).
- `binary.rs`: `mmap_match_implicit`, `mmap_match_explicit`, `mmap_match_near_nul`,
  `mmap_match_count`, `mmap_match_multiple`, `mmap_binary_flag`, `mmap_text_flag`,
  `mmap_after_nul_match` (`--mmap`: the port never memory-maps, D-009).

### Known divergences

Cases where the port is known to differ from rg, and why. They are in no case file, because
a case file must pass whole. Each row was run in session 72 (P10R.7) the way
`scripts/difftest.sh` runs a case (section 4: `env -i HOME=<empty dir> PATH=/usr/bin:/bin`,
`-j1 --no-mmap` before the arguments, stdin from `/dev/null`, stdout to a file) and showed
the difference stated. Run a row again when its reason changes, and remove it when the two
agree.

Setup, in an empty directory: `printf 'bar..\n' >f`, `printf 'hello\n' >h`, and
`cp testdata/rgtest-data/sherlock-nul.txt hay`, `printf 'foo.\nbar\n.\n' >k`.

| Test or command | rg | leangrep | Reason |
|---|---|---|---|
| `-o -e '(?:\w+\.)?\.' f` | `.` and `.` (two matches) | `bar..` (one match) | D-022: rg's `ReverseSuffix` strategy does not return the leftmost-first match. |
| `--column -e '(?:\w+\.)?\.' f` | `1:4:bar..` | `1:1:bar..` | D-022. The line is the same, the column is not. |
| `--mmap -n 'Project Gutenberg EBook' hay` (`mmap_match_explicit`) | line 1 | line 1, then `binary file matches (found "\0" byte around offset 77041)` | D-009: `--mmap` is accepted and ignored. |
| `--color always -e '(?:\w+\.)?\.' f` | `bar`, then `..` in the match colour | `bar..`, all of it in the match colour | D-022. Seen in session 77 (P11.2), when `--color` was ported. |
| `-o -e '(?P<꟎>hello)' h` (the name is U+A7CE) | `hello`, exit 0 | exit 2, "invalid capture group character" | D-023: capture names are checked with regex-syntax's Unicode 16 tables. |
| `-S '꟎a' u` (`u` holds `꟎A`; the character is U+A7CE) | no match, exit 1 | `꟎A`, exit 0 | D-023: grep-regex's smart-case check asks whether the pattern has an uppercase character. U+A7CE is unassigned in Unicode 16 and, in the oracle's newer standard library, an uppercase letter, so rg sees `-S '꟎a'` as mixed-case and matches case-sensitively; the port treats it as lowercase and matches case-insensitively. Seen in session 141 (P12R.5). |
| `--type-add '꟎:*.x' --type-list` (the name is U+A7CE) | the list, with `꟎: *.x` among the types, exit 0 | `rg: invalid definition (format is type:glob, e.g., html:*.html)`, exit 2 | D-023: ignore's `add_defs` requires a type name of alphanumeric characters (`char::is_alphanumeric`); U+A7CE is one in the oracle's standard library and not in Unicode 16. Seen in session 141 (P12R.5). |
| `--count-matches -e '(?:\w+\.)?\.' f` | `2` | `1` | D-022: `--count-matches` counts the matches `-o` prints. Seen in session 97 (P11.5). |
| `-U -n '(?:\w+\.\n\w+\n)?\.' k` | `1:foo.`, `3:.` | `1:foo.`, `2:bar`, `3:.` | D-022 with `-U` (seen in session 99, P11.7): rg finds `.` at 3 and at 9 and never the match over three lines, so line 2 is not printed. The bounds of a match decide the lines, as D-022 said they would. |
| `-U -c '(?:\w+\.\n\w+\n)?\.' k` (also `--count-matches`) | `2` | `1` | D-022 with `-U`: two lines printed, and two matches, against one match over three lines. |
| `-U -v -n '(?:\w+\.\n\w+\n)?\.' k` | `2:bar` | nothing, exit 1 | D-022 with `-U`: the line rg does not print is the one `-v` prints. |
| `-U --vimgrep '(?:\w+\.\n\w+\n)?\.' k` | `k:1:4:foo.`, `k:3:1:.` | `k:1:1:foo.` | D-022 with `-U`: rg has two matches, the port one. |
| `--json -e '(?:\w+\.)?\.' f` | one match, two submatches: `.` at 3 to 4 and `.` at 4 to 5; `"matches":2` | one match, one submatch: `bar..` at 0 to 5; `"matches":1` | D-022: the bounds of a match are in `submatches` and its count is in `stats`. Seen in session 101 (P11.8b). |
| `RIPGREP_CONFIG_PATH=c hello h`, where `c` is the one line `--help` | exit 101: rg panics at `hiargs.rs:116` (`special mode demands short-circuiting`) | `rg: special mode demands short-circuiting`, exit 2 | D-027: rg's second parse sets the special mode and `HiArgs::from_low_args` asserts on it; the port's `fromLowArgs` returns that as an error. A panic is not behaviour to copy. Seen in session 103 (P11.11b). |
| `--hyperlink-format=default hello h` (also `--hyperlink-format=none --hyperlink-format=default`, and the other aliases) | `hello`, exit 0, as without the flag; with `--color always`, as without the flag too. A search with no path argument and `--color always` prints each path as an OSC 8 hyperlink (`file://<host><path>`) | exit 2, "--hyperlink-format: flag is not supported", in all four forms | A-20: of the formats only the empty one and `none`, which turn hyperlinks off, are accepted (P11.17); hyperlinks themselves are skip tier (SCOPE.md). Seen in session 131 (P11.17). |
| `--sort created --files h f` (also `--sortr created`, and a search with either) | `f`, `h` (by birth time, though the arguments say `h f`), exit 0; `--sortr created` prints `h`, `f` | nothing on stdout, exit 2, "sorting by creation time isn't supported: leangrep does not read creation times" | D-027: Lean's `IO.FS.Metadata` has no creation time, so `SortMode.supported` always rejects `created`: Rust's own branch for a system without one, with leangrep's own reason (A-100). rg reads a birth time through `statx`. The official rg 15.2.0 Linux build (`x86_64-unknown-linux-musl`) refuses too, with Rust's "creation time is not available on this platform currently". Seen in session 105 (P11.9a), with `f` made before `h` (setup above). |

More on each row:

- **Match bounds (D-022).** Only the bounds of a match differ, never whether a line has one,
  so the lines printed, `-c`, `-l`, `-v` and the exit code agree, except with `-U`, where a
  match can cross lines and its bounds decide which lines are printed (the four `-U` rows
  above; `later-multiline.sh` holds only patterns on which the two agree). What can differ: `-o`,
  `--column`, the highlighted part under `--color`, `-r`, `--count-matches`, `--vimgrep`,
  `-b` with `-o`, and `--json` (the submatches and their count in `stats`). A second pattern, on
  `printf 'δ__\n' >g`: `-o -e '(?:δ(?-u:\w)|(AA)??)_' g` prints `_` twice in rg and `δ__` in
  leangrep; with `--column`, `1:3:δ__` and `1:1:δ__`.
- **`--mmap`.** Of the 8 `mmap_*` tests of `tests/binary.rs` (listed above as not
  applicable), 5 differ from rg: `mmap_match_implicit`, `mmap_match_explicit`,
  `mmap_match_multiple`, `mmap_binary_flag` and `mmap_after_nul_match`. In each, rg's
  memory-map path prints the matching lines after the NUL byte, or no binary message, and
  leangrep stops at the NUL as the buffered reader does. `mmap_match_near_nul`,
  `mmap_match_count` and `mmap_text_flag` agree.
- **Size limit (D-026).** It applies when rg's prefix literals are exact, the pattern has
  no capture group and no look-around, and it is not anchored at the start (`bar`,
  `-e bar -e foo`, `-i bar`, `-F`, `[abc][123]`). With a capture group, `^`, `-w`, `-x` or a
  repetition the two agree, to the byte at the boundary (`later-search.sh`). A plain alternation of
  3,000 literals or more builds no NFA either since P18.6i (`needles.sh`), up to 1,048,576 needle bytes; above them the engine is built and the limit applies (P18.6i2).
- **Unicode version of Rust's `char` predicates (D-023).** Three rows share one cause: the port
  answers `is_alphabetic` and `is_alphanumeric` from regex-syntax's Unicode 16 tables (D-023), and
  `is_uppercase` (`grep-regex`'s `ast.rs:136`) as unassigned, while the oracle's standard library is newer. The oracle build for the rows above
  is the Arch Linux package `ripgrep 15.2.0-1`, built with rustc 1.97.0 (2d8144b78 2026-07-07) (read
  from `.comment` of `/usr/bin/rg`); another rg 15.2.0 built with another toolchain can differ on
  these scalars, and a toolchain whose Unicode is 16 would agree with the port. U+A7CE (unassigned, category Cn,
  in Unicode 16) is the probe, and the oracle treats it as an assigned cased letter: in `-S` it decides
  grep-regex's uppercase check, in `--type-add` ignore's alphanumeric check, in a capture name
  regex-syntax's. Run: `printf '꟎A\n' >u; rg -S '꟎a' u; echo $?` prints `1`, and
  `.lake/build/bin/leangrep -S '꟎a' u` prints `꟎A`, exit 0; `rg --type-add '꟎:*.x' --type-list`
  lists `꟎: *.x`, and `leangrep` with the same arguments exits 2. D-023's choice of Unicode 16
  tables stands.
- **Capture names.** Classes are not affected: `\pL` and `\w` do not match U+A7CE in either
  binary, and `\p{Cn}` matches it in both.
- **`--sort created`.** Of the five `--sort` and `--sortr` choices only this one differs (D-027).
  No case file uses it: `later-walk.sh` leaves it out and says so.
- **Closed stdin** (`rg foo <&-`) was a candidate for this table; P10R.6 fixed it instead.

## 6. Benchmarks (Phase 12)

`scripts/bench.sh` times rg 15.2.0 and `leangrep` on the same commands and prints, per case,
the fastest of `-n RUNS` wall times (default 3) with every run's time on the line below, the
ratio, both peak RSS (GNU `time`'s `%M`), and whether every run agrees with rg's first run on
stdout and exit code (`ok`). `DIFF` (a wrong answer), `TIMEOUT` (either binary over `-t`) and
`PROFILE FAILED` make the script exit 1 after the last case: a time for a wrong or unfinished
run measures nothing. It is not a test: nothing fails on a slow time.

```
scripts/bench.sh                    # every case, 3 runs each
scripts/bench.sh -n 1 tree_ one_    # one run of the cases whose names start so
scripts/bench.sh -n 1 -p one_dense  # also a CPU profile of leangrep on that case
scripts/bench.sh -n 1 -P 20 one_miss # 20 profiled runs, summed (short cases)
LEANGREP=path/to/old scripts/bench.sh # another binary (made absolute)
scripts/bench.sh --controls -g -n 5 -t 300 # only the three supplementary rows (P18.1), see below
BENCH_DIR=/scratch/corpus scripts/bench.sh # another corpus directory (made if absent)
BENCH_RUNS=/dev/shm/x scripts/bench.sh     # another directory for the runs' output (tmpfs only)
scripts/bench.sh -g -n 9 -t 300            # one batch of a gate's schedule (PLAN.md "Paired timing")
```

- **Runs** as `scripts/difftest.sh` does: `-j1 --no-mmap` first (D-009), an empty environment,
  stdout to a file (the `_pipe` cases to a pipe). A run of either binary that takes longer than
  `-t` seconds (default 120) is killed and the case is `TIMEOUT`. Times include GNU `time`'s
  and `env`'s own start (under 1 ms). The `json_*` cases are compared after difftest.sh's
  `normalise` of elapsed times.
- **Identity.** The header prints a hash (sha256, 16 hex digits) of both binaries, the
  commit the tree is at (`+changes` when `Leangrep/`, `Main.lean`, `c/` or the lakefile differ
  from it: the binary's hash, not the commit, says what ran), and content hashes of `tree/`,
  `one.txt` and `gen/`.
- **Corpus**, made once in `.lake/bench/` (or `$BENCH_DIR`; delete it to rebuild): `tree/` is `reference/`
  without its `target/` directories (cargo output, which `scripts/fetch-reference.sh` does not
  make: `reference/regex-syntax-0.8.11/target/` is one, 52 MB, from an early session), and
  `one.txt` is every file rg searches in `tree/` that holds no NUL byte, concatenated in path
  order. The header prints rg's `--stats` file and byte counts of both (746 files and
  15,658,615 bytes searched; 15,593,146 bytes), so a run on another corpus shows. `gen/`
  holds the controls (P12.8a), made once from `one.txt` or by count: `ml1.txt` and `ml4.txt`
  (1 and 4 MiB of `aaaaaaaaaaaaaax` lines), `slice2.txt` and `slice8.txt` (the first 2,000,000
  and 8,000,000 bytes of `one.txt`), `words100.txt`, `words1k.txt`, `words10k.txt` (identifiers
  of `one.txt`), `ignore.txt` (1,000 rules of five glob shapes), `ignore_strategies.txt` (its 400 names and
  extensions, which globset matches without a regex) and `roots.txt` (the
  directories two levels under `tree/`). Delete `gen/` to remake only those. The corpus is
  made under `flock` on `.lake/bench.lock` (`$BENCH_DIR.lock`, outside the directory), in a
  sibling directory published by one rename, so two invocations that start together on an
  empty directory build it once (the second waits and says so on stderr) and neither sees a
  half-built corpus. It counts as complete when `tree/` and `gen/done` exist; a directory with
  neither is refused with a message, not deleted. `$BENCH_DIR` names another corpus directory
  (default `.lake/bench`); its header hashes tell whether it is the same corpus. The corpus depends on where it is: rg reads
  `.gitignore` files only inside a git work tree, so five crates' own `.gitignore` hide their
  `Cargo.lock` in `.lake/bench` (the leangrep repository: 746 files searched) and not in a directory outside
  any repository (751 files, other `one:` and `gen:` hashes, the same `tree:` hash). Use a `BENCH_DIR` under a
  git work tree, or one whose parent holds a `.git` entry (P18.1's concurrent cold-start test did).
- **Cases** follow ripgrep's `benchsuite` (`reference/ripgrep/benchsuite/benchsuite`):
  `tree_*` for its Linux-tree cases, `one_*` for its one-big-file (subtitles) cases, with words
  of this corpus; plus cases for the port's known costs (`one_dense`, `one_invert`,
  `one_every_line` (`-c ''`: every line a match), `one_only_matching`, `one_multiline`, `tree_type`, `*_pipe`) and `start_*`, a pattern on an
  empty file (compile time without search). The controls of P12.8a follow, by question:
  `ml_dense_*` (dense `-U` counts at two sizes: scaling), `one_miss`, `out_invert_*` and
  `json_invert_*` (two sizes each of Standard and JSON output), `one_only_matching_count`
  and `one_dense_captures`, `one_alternate_casei`, `one_needles_dense` and `one_needles_long` (P13.8: a dense
  case-folded needle set; two 60-byte needles, whose window is long and whose skip bytes are common), `one_unicode_boundary`, and `walk_*` and
  `compile_words_*` (many roots, many ignore rules, `-F -f` lists on an empty file). The dense controls of P18.1 come
  last: `one_count_dense` (`-c e`: 24% of the lines match, one engine entry for each),
  `one_count_matches_dense` (`--count-matches e`: 746,226 matches, the iteration inside a
  line), `one_only_matching_dense` (`-c -o '[A-Z]\w+'`, which rg counts as matches: 322,147,
  the same iteration through the lazy DFA), `one_count_invert_dense` (`-c -v e`: the invert
  path without printing), and `one_words_100`, `one_words_1k`, `one_words_10k` (the `-F -f`
  word lists searched in `one.txt`; `compile_words_*` only compile them). They stand after the
  47 earlier cases, which `scripts/mean-table.py` also averages on their own.
- **The supplementary suite (`--controls`, P18.1).** `scripts/bench.sh --controls [-g] [-n N] [-t S] [PREFIX...]`
  runs only three checked rows, `ctl_short_lines` (`-c .` on 65,536 lines of 15 letters plus LF),
  `ctl_long_lines` (the same command on 256 lines of 4,095 letters plus LF: both files are
  1,048,576 bytes and every line matches, so the pair says what a line costs against what a
  byte costs) and `ctl_words_100_w` (`-c -w -F -f words100.txt` on `one.txt`), and never the 54
  cases; without `--controls` they never run. Rows, columns and the `ok`/`DIFF` check are those
  of the 54 cases, and grep has arguments for all three. The two synthetic files are in
  `controls/` of the corpus (made on first use, under the lock, published by a rename), not in
  `gen/`, so the `gen:` hash of the 54 cases does not move; a `--controls` run prints their hash
  on a `controls:` header line. The three rows stay in the no-regression gate but outside the
  historical geometric means (PLAN.md Phase 18 rule 6).
- **Precision and private paths (P18.1).** Each run is timed with the nanosecond clock (`date
  +%s%N`), and the raw run lists (the `ms:` and `grep:` lines) are milliseconds with six
  decimals, which is exact nanoseconds (`7.471719`); the cell is the fastest run cut to a
  millisecond. `mean-table.py` reads this form and the older whole-millisecond logs, as integer
  nanoseconds (never through a float). Every invocation makes its own directory
  `$BENCH_RUNS/run.XXXXXX` for rg's reference output, the output of each run and the peak-RSS files,
  so two invocations can run at once; it is removed on exit.
- **The runs are on a RAM disk (P18.1b, A-35).** `$BENCH_RUNS` defaults to `/dev/shm/leangrep-bench-UID`
  (made if absent), so that a timed run's stdout costs no disk I/O; the script exits 2 with a message when
  `stat -f -c %T` of it is not `tmpfs` (`BENCH_RUNS=<a directory on the disk>` is how to see the
  refusal), and the header prints `runs dir: /dev/shm/leangrep-bench-UID/run.XXXXXX (tmpfs)`. The corpus
  stays in `$BENCH_DIR` on the disk (it is read, not written). The profiles of `-p` and `-P N` are written
  to the disk, in `$BENCH_DIR.runs/prof.XXXXXX` (`.lake/bench.runs/`), which is kept: the header
  prints `profiles: .../prof.XXXXXX (kept)` and each report is `CASE.txt` there (older runs' profiles are in
  `.lake/bench.runs/run.XXXXXX/prof/` and `.lake/bench/prof/`).
- **GNU grep (`-g`, added after Phase 17).** `scripts/bench.sh -g` also times GNU grep
  (`$GREP`, default `/usr/bin/grep`, which must print `grep (GNU grep)`: in an interactive
  shell `grep` may be a wrapper around ugrep, which the script refuses). Two columns are
  appended after `output`, so a row without `-g` is a prefix of a row with it; a second line
  under the case lists grep's runs. grep has other flags, so each case has its own arguments
  (`grep_case` in the script) chosen to do rg's job and give rg's bytes:
  - **Locale decides what is comparable.** The harness runs under `env -i`, so the locale is
    set explicitly. `grep-U` is `LC_ALL=C.UTF-8` and is the like-for-like column: rg is
    always Unicode (`\w`, `\s`, `\b`, `-i`, `\p{..}`), and `C.UTF-8` has codepoint ranges
    (`[A-Z]` is ASCII only, as in rg; `en_US.UTF-8` collates). `grep-C` is `LC_ALL=C`: bytes
    and ASCII-only classes, much faster on the Unicode-heavy cases, **not equivalent to rg**
    there. Its output passes the check only because this corpus has no non-ASCII word
    characters in what those patterns match. Compare against `grep-U`.
  - **Searching.** No `-j1`/`--no-mmap` for grep (single-threaded, no mapping). A tree case is
    `grep -r -I --exclude-dir='.*' --exclude='.*'` and no path (so the walk is timed, as rg's
    is); a single file (`one`, `empty`, `gen:`) is `-a`, because rg searches a file with no NUL
    as text, while grep in a UTF-8 locale stops at a line that is not valid UTF-8 (`one.txt`
    has 156,405 such lines: without `-a`, `-v` prints 641,030 of 797,435 lines and then
    "binary file matches"). `-E` where the pattern has `\w`, `\s`, `\b`, an alternation or an
    interval; `-F -f` for the word lists; `-P` only for `\p{Greek}`, which must be `\p{sc:Greek}`
    (PCRE2's `\p{Greek}` is Script_Extensions, rg's is Script) and is a different engine than
    the `-E` cases; `-t rust` is `--include='*.rs'`.
  - **The file set is not identical, and the header says by how much.** grep's globs match
    base names only, so it cannot express rg's `.gitignore` and `.ignore` rules: rg searches
    `ripgrep/.github/` (an `.ignore` whitelist) and skips five gitignored `Cargo.lock` files;
    the header prints "rg only 6 files 26671 bytes; grep only 5 files 9892 bytes" of 746 files
    and 16.9 MB (0.2%). `-I` also leaves a file at its first matching line that is not valid
    UTF-8 (12 corpus files are not, legacy CJK test data in `encoding_rs`, 0.5 MB).
  - **A cell holds a time only if grep's stdout and exit code are exactly rg's** (`gcheck`,
    read-only against rg's first run), as for leangrep: a time for a wrong answer measures
    nothing. The one allowed difference is `-c` on a file with no match (rg prints nothing,
    grep prints `0`, both exit 1: `one_miss`). Otherwise the cell says `DIFF`
    (`tree_unicode_greek` in `grep-U`: grep gives 2,837 of rg's 2,897 lines, the 60 missing
    ones in `jis0212_in.txt` and `sherlock.br`, files grep abandons as invalid UTF-8; the raw
    times are on the line below), `n/a` where grep has no such feature (`--files`, `walk_*`,
    `json_*`, `-r` replacement, `-U`, a count of matches, `--count-matches` or `-c -o` (grep's `-c`
    counts lines); `-z` and a bare `-o` are other models, not approximations), or `TIMEOUT`.
    grep's cells are informational: they never change the exit status.
  - Cells of a few milliseconds (`start_*`, `compile_words_*`, `one_miss`, `one_literal`) are
    dominated by process start and the page cache: do not read ratios into them. Use `-n 5`
    or more when comparing against grep.
- **The table of means** (session 220; PLAN.md Phase 18 rule 6). `python3 -I scripts/mean-table.py BASE.txt NEW.txt
  [BASE_LABEL NEW_LABEL]` reads two outputs of `scripts/bench.sh -g -n N` on the same cases and prints a Markdown
  table of the **mean** of the N runs of every case (the script's own row shows the best): rg, grep in both locales,
  leangrep before and after, the change, and leangrep after against rg and `grep-U`; then the geometric means, the
  cases more than 8% slower on the mean, and, when there are more than 47 cases, a second line of geometric means
  over the first 47 (the cases of every table before Phase 18), so that old and new tables compare. A file argument
  may be several outputs of one binary, comma-separated (their runs are pooled: paired batches). The same file
  twice gives a baseline table. It is the `mean_table.py` of A-27 and A-28, which was kept outside the repository;
  on the four files of Phase 13's final table it prints that table's last line (0.689, 3.57x, 2.50x).
- **The gate reading of `mean-table.py` (P18.1; on medians since P18.1b, A-35).** After the geometric means
  the script prints the Phase 18 reading of the same two files, in integer nanoseconds only (no float decides),
  headed "decision on medians (A-35)". For a case, `m2(X)` is twice the median of the pooled leangrep samples of
  X (the two middle samples summed for an even count, twice the middle one for an odd count: exact; pooled
  files add their samples). The case is *eligible* iff `m2(A) >= 60,000,000` (a median of at least 30 ms); among
  eligible cases a *regression* is `100 x m2(B) > 108 x m2(A)` and a *target gain* is `100 x m2(B) < 92 x m2(A)`.
  It lists the eligible regressions and gains, every eligible case with the medians of A and B in ms (three
  decimals), the percent change and its verdict, and every case under the floor as `info` with its medians,
  percent change and absolute delta in ms: those rows are never a regression or a gain. The table, its mean
  columns, the geometric means and the line "Cases more than 8% slower on the mean" are still means, as in every
  earlier table (on the logs of P18.4 that part of the output is byte for byte what it was). The reading also
  checks that every case is in both files with the same N and that every `output` verdict is `ok` (leangrep and rg
  agreed with rg's first run; a grep cell's `DIFF` is not checked); when not, it prints `GATE INVALID` with each
  reason and exits 1. `python3 -I scripts/mean-table.py --self-test` checks the boundaries on medians (10 -> 11
  ms and 29.999 -> 33 ms informational; 30 -> 32.4 ms exactly at the tolerance, not a regression; 30 ->
  32.400001 ms and 30 -> 33 ms regressions; 30 -> 27 ms a gain; 30 -> 27.6 ms exactly at the tolerance; 30.49 ->
  32.51 ms decided on the unrounded values, not as 30 -> 33), the median of an odd and of an even count
  (18 samples: the mean of the two middle ones, exact), a case whose mean is at least 30 ms and whose median is
  below it (informational), a case with two modes (A seven samples of 450 ms and two of 650, B five and four:
  the means differ by +9.0%, the medians are equal, so within), N = 2 pooling, the parser on an old integer log
  and a new decimal one, and the validity checks; it exits 1 on a failure.
- **Phase 18 comparisons (A-35).** Each gate is a schedule of two batches of `-g -n 9 -t 300` per binary in the
  order A, B, B, A, for the 54 cases and again with `--controls`, each batch started with a 1-minute load under 2
  and its `uptime` recorded, the runs on the RAM disk above; the decision reads the medians of the pooled 18
  samples (the gate reading above), the table's means being kept for comparison with earlier tables. The one
  confirmation schedule, and the rule that a schedule is repeated only for a mechanical reason (a row that is
  not `ok`, a nonzero exit status, an interrupted invocation, `GATE INVALID`, a load of 2 or more at the start
  of a batch), are in PLAN.md "Paired timing and safe task rollback"; they are not repeated here. Retain
  both pair results (`A1,A2` against `B1,B2` is the pooled reading; `A1` against `B1` and `A2` against `B2`
  are the pairs) and all raw samples. Report cases whose A median is under 30 ms with their absolute and
  percentage changes and check their outputs. Report the controls separately from the historical 54-case table.
  Layout diagnostics use the exact failing command and input. They accompany the elapsed-time result.
- **Profiles.** `perf` cannot open events on this machine (`perf_event_paranoid` is 2, and
  even `cpu-clock:u` fails); gperftools' sampling profiler works. `-p` runs leangrep once with
  `LD_PRELOAD=libprofiler.so CPUPROFILE=$PROF/CASE.1.prof` (`$PROF` is the invocation's profile directory on the disk, printed in the header; 1,000 samples a
  second) and prints the top of `jeprof --text` (or `pprof`), kept as `$PROF/CASE.txt`; `-P N`
  makes N runs, `CASE.1.prof` to `CASE.N.prof`, which the reader sums. A case of 20 ms gives
  about 20 samples a run: sum enough runs to rank its functions, and give the sample count
  with any fraction. Profiled runs have address-space randomisation off (`setarch -R`), or
  the reader cannot put the samples of several runs under one symbol; they are checked
  against rg's output like the timed runs, and a run that wrote no profile, or a reader that
  fails or prints no `Total:` line, is `PROFILE FAILED`. Old profiles of a case are removed
  first. Give the reader the binary at the path the runs used. Further views of a kept profile:
  `jeprof --text --cum BIN PROF` (by inclusive time), `jeprof --text --focus=REGEX BIN PROF`
  (only the samples under a function: `--cum` with `--focus=lean_alloc_small_object_core`
  lists who allocates). `--lines` prints `??:?`: the generated C has no debug lines. A libc
  function without an exported symbol is shown under a neighbour's name (`memcpy` as
  `_dl_mcount_wrapper@GLIBC_2.2.5`); `--focus` on it shows its callers. `go tool pprof` reads
  the file but did not resolve symbols.
- **Inner literals off.** `LEANGREP_NO_INNER_LITERALS=1 scripts/bench.sh ...` runs leangrep
  without grep-regex's inner-literal regex (P12.6): `Core/Main.lean` drops `fastLineRegex`
  when the variable is set, and `bench.sh` keeps it through its empty environment. Not an rg
  feature; the output is the same either way, so it only compares speed on one build.
- The baseline and its profiles are in PROGRESS.md (session 118), the expanded matrix in
  session 128; PLAN.md Phase 12 says which case each task should move. The 54-case baseline of
  Phase 18 is in the session of P18.1.

## 7. Proofs

`LeangrepProofs` (PLAN.md Phase 13) is a second Lean library, a default Lake target that nothing
imports. It holds theorems about the port and is not run by any suite.

- **What `lake build` checks.** It builds `LeangrepProofs`, so every theorem is checked by Lean's
  kernel. A proof that stops compiling fails the build; that is a failing test (CLAUDE.md "Also").
  Repair the proof or undo the change; never delete or weaken a theorem.
- **The axiom guard.** Each theorem a task's "done when" line names has, right after it,
  `#guard_msgs in #print axioms NAME` with the message Lean printed. The build fails if the proof
  ever depends on anything but `propext`, `Classical.choice` and `Quot.sound` (a `sorryAx` or
  `Lean.ofReduceBool` there means the proof is unfinished). No other axiom is allowed: until P13.21
  (session 194) `bv_decide` axioms from `LeangrepProofs/BitMask.lean` were, and the lint check rejects
  the word `bv_decide` in the whole library now.
- **The two lint checks** (`scripts/lint.sh`). One rejects `admit`, `native_decide`,
  `implemented_by`, `unsafe`, and `axiom`, `partial`, `opaque` declarations in `LeangrepProofs`
  (the check for `sorry` covers every `.lean` file). The other rejects any `import LeangrepProofs`
  outside the library, so the proofs cannot reach `leangrep` or the tests. A third compares the
  `-- BEGIN matchesB` to `-- END matchesB` block of `Tests/Glob.lean` with the same block of
  `LeangrepProofs/Globset/Glob.lean` (P13.17: one text, run by suite `glob` and proved about).
- **A proof is not a test of speed.** It says the code is right, not that it is fast. A task that
  replaces a hot path by a proved one still runs the benchmark gate (section 6, PLAN.md Phase 13
  rule 7).
- **Every proved statement also has an executable check** in a suite (PLAN.md Phase 13 rule 3),
  added and passing before the proof. The check runs the statement's own hypothesis and conclusion
  on small inputs, on the same definitions, so a false statement is found by `lake test` before
  hours go into a proof, and a later change to the port that breaks the statement shows in both
  places.

## Experiments

`scripts/rss-growth.sh` (P17.5) is the other measurement, also not a test: the peak RSS (`%M`) and
the wall time of the real binary over thousands of short files at several `--dfa-size-limit`
values, with every output hashed and compared with the run that builds no lazy DFA. The
`search-worker` suite prints the per-file occupancy of each cache; this prints what the process
holds. The two numbers differ (Rust's `memory_usage` controls eviction; the process also holds
Lean's storage and the tables each cache retains), and PROGRESS.md reports both.

`tools/dfaprobe/DfaProbe.lean` (P12.12, `lake build dfa_probe`) is not a test: it times the dense
DFA against the PikeVM on a file. It checks that both give the same matches. Usage in its header.

# PLAN

Port of ripgrep 15.2.0 to Lean 4. Read CLAUDE.md first; DECISIONS.md binds this plan.

Contents: [how to use](#how-to-use-this-file) · [survey](#survey) ·
[phases](#phases) · tasks for phases [1](#phase-1-foundations) [2](#phase-2-regex-syntax)
[3](#phase-3-regex-engine) [4](#phase-4-matcher) [5](#phase-5-searcher) [6](#phase-6-printer)
[7](#phase-7-globset) [8](#phase-8-ignore-and-walker) [9](#phase-9-cli)
[10](#phase-10-ripgreps-integration-tests) [10R](#phase-10r-fixes-from-the-review)
[14](#phase-14-reverse-nfa) [15](#phase-15-byte-classes-the-sparse-dfa-search-determinization)
[16](#phase-16-dense-dfa-determinization-into-it-minimization) [11](#phase-11-later-tier)
[12R](#phase-12r-review-follow-up) [12](#phase-12-performance)
[17](#phase-17-the-lazy-dfa-hybrid) [13](#phase-13-proofs)
[18](#phase-18-performance-round-two)

## How to use this file

- A task is one session's work: implement it **and** make its tests pass.
- Status markers: `[ ]` not started, `[~]` in progress, `[x]` done. Only the session that makes
  the "done when" line true may write `[x]`.
- **Next task** = the first `[ ]` or `[~]` task, in file order, whose dependencies are all `[x]`.
  File order is the order of work, not of phase numbers: Phases 14 to 16 (session 80) stand
  before Phase 11, P11.4b stands inside Phase 15, after the task that unblocks it, and Phase
  17 (session 149) stands after Phase 12. Phase 18 (session 220) stands last; its steps P18.5 and
  P18.6 carry no status marker and are not tasks until the user has planned them (A-29). P18.2
  was planned in session 221 (A-30) as P18.2a to P18.2e, P18.3 in session 222 (A-31) as
  P18.3a to P18.3c, and P18.4 in session 223 (A-32) as P18.4a and P18.4b. Each step is built on
  its own branch (`p18.2`, `p18.3`, `p18.4`), and until its closing task (P18.2e, P18.3c, P18.4b)
  its markers are on that branch: once the step's worktree exists (`git worktree list`), read
  PLAN.md there to find the step's next task (PLAN.md P18.2, P18.3, P18.4).
- "Done when" always also requires: `lake build` succeeds, `scripts/lint.sh` prints `lint: ok`,
  and no test suite that passed before now fails.
- `lake test -- NAME` runs the suites whose name starts with NAME (register new suites in
  `Tests/Main.lean`). A skipped test is not a pass; a "done when" line says which skips may
  remain. Check counts ("at least 40 checks") are floors that stop a suite passing vacuously.
- If a task turns out too big, split it here (P2.4 becomes P2.4a and P2.4b, each with its own
  "done when"), finish a coherent piece, and log the rest in PROGRESS.md.
- Rust paths are relative to `reference/`; Lean paths to the repository root. PORT_MAP.md has
  the complete file mapping.
- Sizes in the survey are **code lines**: non-blank, non-comment, without unit-test modules.

## Survey

### ripgrep crates (`reference/ripgrep/crates/`)

| Crate | What it does | Code lines | Port difficulty | Skip |
|---|---|---|---|---|
| grep-matcher (`matcher`) | The `Matcher` trait every searcher and printer is written against: find, captures, replace with `$1` interpolation, line-terminator hints. | 890 | Easy. One class, default methods, small types. | Nothing. |
| grep-regex (`regex`) | Implements `Matcher` with regex-automata. Parses patterns, applies smart case, `-w`, `-x`, fixed strings; strips the line terminator from the pattern so matches cannot span lines. | 1,310 | Medium. Small, but walks the AST and HIR in detail, so it needs regex-syntax done first. | `literal.rs` (430 lines, inner-literal optimisation) until Phase 12. |
| grep-searcher (`searcher`) | Reads input and finds matching lines: rolling line buffer, line counting, context, invert, binary detection, multi-line mode. Reports events to a `Sink`. | 2,420 | Medium to hard. The search loop in `core.rs` is intricate state, and 37 tests with exact expected output pin it down. | `mmap.rs`; encoding transcoding; the multi-line strategy until Phase 11. |
| grep-printer (`printer`) | Three sinks: `Standard` (grep-like lines), `Summary` (counts, file lists, quiet), `JSON`. Colours, replacements, column limits, hyperlinks. | 3,900 | Hard by volume. `standard.rs` (1,170 lines) has many interacting options; 74 tests with exact output. | Hyperlinks (650 lines). Colour, replace, JSON, stats, multi-line printing until Phase 11. |
| grep-cli (`cli`) | Helpers for command-line tools: is stdin readable, is stdout a terminal, buffered stdout, size parsing (`10M`), escapes, pattern files, decompression, running child processes. | 990 | Easy. | `decompress.rs`, `process.rs`, `hostname.rs` (out of scope). `human.rs`, `escape.rs`, `pattern.rs` until Phase 11. |
| globset | Parses globs and matches paths. Translates each glob to a regex, then picks a fast strategy (literal, extension, prefix, suffix, Aho-Corasick) or falls back to the regex. | 1,770 | Medium. The glob-to-regex translation is small and has 50 exact-string tests. | All non-regex strategies until Phase 12 (same results, D-013); `serde_impl.rs`, `fnv.rs`. |
| ignore | gitignore parsing and matching, file types (`-t`), overrides (`-g`), the per-directory stack of ignore files with precedence rules, and the directory walker (serial and parallel). | 3,820 | Hard. Precedence between `.ignore`, `.gitignore`, `.git/info/exclude`, global and parent files is subtle; the walker needs real directories to test. | The parallel walker (about half of `walk.rs`); `same_file_system`. Symlink following, file-size filter, sorting until Phase 11. |
| core (`crates/core`) | The `rg` binary: 104 flag definitions, two-stage argument parsing (`LowArgs`, `HiArgs`), config file, search and `--files` drivers, messages, help and completion generation. | 10,140 (`defs.rs` alone is 6,550, mostly help text and 112 per-flag tests) | Medium. Mostly breadth. `hiargs.rs` (1,080 lines) holds the many default rules that depend on terminal state and path count. | Parallel drivers, `--generate` (man page, completions), rg's long help text, PCRE2 paths. Config file and logging until Phase 11. |
| grep-pcre2 (`pcre2`) | PCRE2 matcher. | 570 | - | All (out of scope). |
| grep (`grep`) | Facade re-exporting the crates above. | 20 | - | All. |

### Dependency crates (`reference/<name>-<version>/`)

| Crate | What it does | Code lines | Port difficulty | Skip |
|---|---|---|---|---|
| regex-syntax 0.8.11 | Pattern string to AST (`ast/parse.rs`), AST to HIR (`hir/translate.rs`) with Unicode classes and case folding, interval sets, UTF-8 range sequences, literal extraction. | 9,470 plus 33,300 lines of Unicode tables | Hard, and the largest single piece. The parser has many error cases; the translator's class and case-folding rules must be exact. Tables are data (D-007). | `ast/visitor.rs`, `hir/visitor.rs` (heap-based traversals that Rust needs to avoid stack overflow; use recursion, the nest limit bounds depth). `hir/literal.rs` (890 lines) and `rank.rs` until Phase 12. |
| regex-automata 0.4.15 | Regex engines over one NFA: PikeVM, bounded backtracker, one-pass DFA, lazy DFA, dense and sparse DFAs, and `meta::Regex`, which picks among them and adds literal prefilters. | 28,000 | Hard, but only a quarter is needed (see below). | About 21,000 lines: `dfa/` (7,800), `hybrid/` (2,400), most of `meta/` (4,200), `range_trie.rs`, `literal_trie.rs`, `util/alphabet.rs`, `determinize/`, `wire.rs`, `pool.rs`, `lazy.rs`, prefilters. |
| regex 1.13.0 | The public `Regex` API over `meta::Regex`. | 3,360 | - | All. ripgrep calls regex-automata directly. Only its `testdata/` is used. |
| memchr 2.8.3 | `memchr`, `memrchr`, two- and three-byte variants, substring search (`memmem`), with SIMD back ends. | 7,050 | Easy: the portable fallbacks are a few dozen lines. | All SIMD (`arch/x86_64`, `aarch64`, `wasm32`, `generic`, `vector.rs`), about 5,500 lines. Two-Way and Rabin-Karp until Phase 12. |
| aho-corasick 1.1.4 | Multi-literal search. | 9,490 | - | All. Only used by fast paths (D-013). |
| bstr 1.13.0 | Byte strings that are "probably UTF-8": lossy decoding, lines, trimming, find, escaping. | 5,740 | Easy for the dozen functions ripgrep uses. | Grapheme, word and sentence segmentation; `io.rs`; trait plumbing. |
| walkdir 2.5.0 | Recursive directory iteration with depth limits, sorting, symlink following and loop detection. | 890 | Easy to medium. | Loop detection by device and inode (D-014); `contents_first`; `same_file_system`. |
| same-file 1.0.6 | Tests whether two paths are the same file by device and inode. | 300 | - | All (D-014: replaced by a `realPath` comparison). |
| termcolor 1.4.1 | Coloured terminal output; ANSI escapes on Unix, console API on Windows. | 1,720 | Easy for the ANSI writer (about 300 lines). | Windows console; `BufferWriter` for threads. |
| lexopt 0.3.2 | Minimal argument lexer: short clusters, `--long=value`, `--`. | 580 | Easy. | `OsString` and Windows handling. |
| encoding_rs, memmap2, crossbeam-*, pcre2, serde, serde_json, textwrap, log, anyhow | Transcoding, mmap, thread queues, PCRE2, serialisation, help wrapping, logging, errors. | - | - | All. Out of scope, or replaced by a few lines of Lean (a JSON writer for `--json`, `Except` for errors). |

### regex-automata: which engine first

**Port the Thompson NFA compiler and the PikeVM. Skip every DFA.** (DECISIONS.md D-006.)

| Engine | Code lines | Verdict | Reason |
|---|---|---|---|
| Thompson NFA (`nfa.rs`, `builder.rs`, `compiler.rs`, `map.rs`) | 2,100 | **Port first** | Every engine runs on it. Forward compilation only; the reverse NFA exists for the DFAs. |
| PikeVM (`pikevm.rs`) | 860 | **Port first** | The only engine that handles everything: all 18 look-around kinds including Unicode word boundaries, captures, multi-pattern, anchored and earliest search, unbounded haystacks. `meta` ends at it on every fallback path, so a facade over it alone gives the leftmost-first results `meta::Regex` documents. Two of rg's fast paths do not: known divergences (D-006 as corrected, D-022). Linear time, so no pathological patterns. |
| Bounded backtracker (`backtrack.rs`) | 600 | Later (Phase 12) | Faster than the PikeVM on short haystacks, such as a single line. It refuses long haystacks, so it can never be the only engine. |
| One-pass DFA (`dfa/onepass.rs`) | 1,400 | Skip | Speeds up capture extraction for a subset of anchored regexes. Only `-r` and `-o` would benefit. |
| Lazy DFA (`hybrid/`) | 2,450 | Skip for now | This is where rg's speed comes from, but it needs determinisation, byte classes, cache eviction, and a reverse DFA to find match starts. Reconsider after profiling in Phase 12. |
| Dense and sparse DFAs (`dfa/dense.rs`, `sparse.rs`, ...) | 6,400 | Skip | Ahead-of-time DFAs; `meta` only uses them for tiny regexes. |
| `meta` strategies and prefilters | 4,200 plus `util/prefilter/` | Facade now, prefilters in Phase 12 | Literal prefilters are the cheapest big speed-up, and need `hir/literal.rs`. |

Supporting pieces to port with the PikeVM: `util/look.rs` (930 lines), `util/captures.rs`
(630), `util/search.rs` (530), `util/iter.rs` (320, the rules for iterating past empty
matches), `util/empty.rs`, `util/sparse_set.rs`, `util/primitives.rs`, `util/syntax.rs`.

**Amended in session 80 (DECISIONS.md A-12, D-024).** The survey above is the plan of session
0. Since then the user asked for three more pieces, planned as Phases 14 to 16: the reverse
NFA (the table's first row said "forward compilation only"), the search of a sparse DFA with
byte classes and the shared half of the determinizer, and the dense DFA with determinization
and minimization (the "Dense and sparse DFAs" row said "Skip"). Of the skip list in the
regex-automata row above, `util/alphabet.rs`, `determinize/`, `wire.rs` and most of `dfa/`
are now planned; the lazy DFA (`hybrid/`), the one-pass DFA, `range_trie.rs`, `pool.rs`,
`lazy.rs` and the prefilters are still skipped. bstr's grapheme segmentation, which the bstr
row skips, is ported for `--max-columns-preview` (P15.5). `meta` still searches with the
PikeVM only.

**Amended in session 110 (DECISIONS.md A-17, D-028).** The `encoding_rs` row's "All" no
longer holds for two crates: encoding_rs's UTF-16 decoder (P11.14a) and encoding_rs_io's
`DecodeReaderBytes` (P11.14b) are ported, because rg transcodes every file that starts with a
UTF-16 BOM; the grep-searcher row's "encoding transcoding" skip goes with them. Every other
encoding stays out of scope (`--encoding`).

**Amended in session 149 (DECISIONS.md A-21, D-031).** The "Lazy DFA" row's "Skip for now"
ended: the user asked for the lazy DFA (`hybrid/`, 2,313 code lines by this session's count:
`dfa.rs` 1,240, `search.rs` 553, `regex.rs` 250, `error.rs` 159, `id.rs` 111), and Phase 17
ports it and puts it in `meta`'s `Core`, in front of the PikeVM, as rg has it. What the row
said it needs is there: determinisation and byte classes (Phase 15), the reverse NFA (Phase
14). Cache eviction comes with it. Still skipped: the one-pass DFA, the bounded backtracker,
the dense DFA inside `meta`, the three reverse strategies, `range_trie.rs`, `pool.rs` (PR-12
is about what the pool does), `lazy.rs`.

## Phases

| Phase | Content | Tasks | Sessions (estimate) |
|---|---|---|---|
| 0 | Planning (this session) | - | done |
| 1 | Foundations: byte utilities, boundary signatures | 7 | 7 to 9 |
| 2 | regex-syntax: parser, HIR, Unicode tables | 13 | 14 to 18 |
| 3 | regex-automata: NFA, PikeVM, `meta` facade | 11 | 12 to 16 |
| 4 | grep-matcher, grep-regex | 3 | 3 to 4 |
| 5 | grep-searcher | 7 | 7 to 9 |
| 6 | grep-printer (core), first end-to-end slice | 5 | 5 to 7 |
| 7 | globset | 2 | 2 to 3 |
| 8 | ignore, walker | 5 | 6 to 8 |
| 9 | CLI. **P9.5 is the first usable version** | 6 | 7 to 9 |
| 10 | ripgrep's own integration tests, core tier | 6 | 6 to 8 |
| | **Core tier complete** | **65** | **about 70 to 90** |
| 10R | Fixes from the review of phases 1 to 10 (A-10) | 10 | 8 to 11 |
| 14 | Reverse NFA (A-12; was P11.16) | 2 | 2 |
| 15 | Byte classes, sparse DFA search, bstr graphemes, determinizer states and transitions (A-12) | 8, and P11.4b | 9 to 11 |
| 16 | Dense DFA: determinization, acceleration, minimization, serialisation (A-12) | 4 | 5 to 8 |
| 11 | Later-tier features. P11.1 to P11.15 and P11.17 done (every later-tier flag, UTF-16 transcoding, file names and arguments that are not UTF-8; Q-16 answered as A-18). P11.17 (`--hyperlink-format` empty or `none`) and P11.18 (logging facade) added in session 129 (A-20) | 16 ids (P11.16 became Phase 14; P11.4b is listed in Phase 15; P11.4, P11.8, P11.9, P11.11 and P11.14 are two tasks each, a and b; P11.15 is four, a to d: Q-16 was answered A and 2a) | 18 to 24, and 6 more for P11.14 and P11.15 (session 110) |
| 12R | Review of the project at `e88ffef`. Differential harness, live input and output, DFA windows, stdout identity, Unicode documentation and two optimizations | 11 | 11 |
| 12 | Performance. P12.1 done (session 118): the benchmark, the baseline, and P12.2 to P12.8 written from its profiles. P12.2 done (session 120), P12.3 (session 122), P12.4a (session 123), P12.4b (session 124), P12.5 (session 125), P12.6 (session 126), P12.7 (session 127), P12.8a (session 128, which wrote P12.8b to P12.13), P12.8b (session 129; P12.10 split into a and b, A-20), P12.10a to P12.13 (sessions 144 to 148) | 16 (P12.4, P12.8 and P12.10 are two each) | 16 |
| 17 | The lazy DFA (`hybrid/`) and its use by `meta` (A-21, D-031; planned in session 149), and a matcher cache kept between searches (PR-12, A-22). P17.6 is two tasks and stands before P17.5 | 7 | 7 to 9 |
| 13 | Proofs (A-24, PR-14; planned in session 158): a proof library that nothing imports; the packed multi-needle search proved leftmost-first and the skip scan it licenses; `memchr` and lines; one opening task each for the prefilter contracts, `meta`'s dispatch, glob sets, and interval sets with UTF-8 sequences. Session 195 (A-26, A-27): the user answered Q-21 (yes, `memchr` and its five siblings may use SIMD; no theorem may break: P13.12, and P13.12b for the four siblings), Q-26, Q-27 and Q-28 (yes: `canonicalize` sorts with `Array.mergeSort`, P13.33 with a gate on the mean of five runs of every case). Session 159 (PR-15, A-25): the glob milestone, P13.17 to P13.20 (a semantics of glob tokens; three strategies that are not Rust's, proved against it and then used); P13.15 and P13.16 restated after their statements were run; P13.21 removes `bv_decide`. Session 203: P13.15 done (the gitignore half proved: `matchedStripped_spec`, `matchedStripped_lastRule`, `matched_eq_combine`) and its twelve follow-up tasks P13.45 to P13.56 written (the glob half: extractors, the set's tables and strategies, the sort, `GlobSet.matchesCandidate_spec`). Session 212 (A-28): the user answered Q-29 yes (`mergeSort` in `matchesCandidate`, PR-19 option A, with a gate on the mean of five runs of every case and the whole before/after table with rg and grep shown to the user; P13.55 runs last) and allowed `matches` in `Glob.ext` and `Glob.suffix` (P13.46, P13.49). Nothing in Phase 13 waits for the user; Q-19 holds back no Phase 13 task. **Session 219: P13.56 done, so Phase 13 is complete** (`GlobSet.matchesCandidate_spec`: a glob set returns exactly the globs that match, ascending, each once). What stays tested, not proved: the regex link `RegexAgrees` (A-25), Two-Way's agreement with the naive search (`hTW`), the C `memchr` against its Lean body, and `hsz`; the `meta` dispatch theorems (P13.14, P13.30, P13.31) are relative to `Hyp`, `HypHalf`, `HypIsMatch` and `HypSlots` (the lazy DFA agrees with the PikeVM when it answers; the PikeVM's answer does not depend on the cache); and two scope limits: `GlobSet.matchesCandidate_spec` holds for paths with a file name (`HasName`; a path ending in `..` has none in Rust's basename and extension strategies), `Core.searchSlots_eq_nofail` for fresh capture arrays (`GoodSlots`; a `Captures` reused by `tryCapturesIterAt`, the `-r`/`--json` iteration, is outside it) | 58 | 21 to 58 |
| 18 | Performance, round two (A-29, PR-20; planned in session 220): each fast path proved equal to the code it replaces. P18.1 adds seven bench cases (dense matches, `-F -f` word lists searched) and records the 54-case baseline. P18.2, the sink and printer path, was planned in session 221 (A-30) as P18.2a to P18.2e: attributes that inline one line's path, the search compiled once for each printer's sink, `trimLineTerminator` without its copy, then the table and the merge. P18.3, the search entry, was planned in session 222 (A-31) as P18.3a to P18.3c: attributes that inline the lazy DFA's entry, the fast path's loop as a recursion proved equal to the `for` loop, then the table, the merge and rule 7. P18.4, two needle items, was planned in session 223 (A-32) as P18.4a and P18.4b: `verify` as a loop over machine words proved equal to its first form, then the table and the merge; the brief's second item, no Rabin-Karp prefilter above 64 needles, was measured and is not planned (Q-34). P18.5 and P18.6 are steps the user plans one by one before implementation: regex compile (`ByteSet`, the UTF-8 sequences), and a port of Aho-Corasick, last. Each step is built on its own branch and merged only if it makes a target case faster | 11 tasks and 2 steps not planned yet | not estimated |

The rows are in the order of work (DECISIONS.md A-13): Phases 14 to 16 were planned in
session 80, when Phase 11 had reached P11.4a, and run before its remaining tasks.

Dependencies between phases: 1 → 2 → 3 → 4 → 5 → 6; 7 needs 3; 8 needs 7; 9 needs 6 and 8;
10 needs 9. Phase 7 and 8 tasks may be done before Phase 5 and 6 if a session is blocked.
14 needs 3; 15 needs 3, and its last task needs 14; 16 needs 15. The remaining Phase 11
tasks need none of the three, except P11.4b (needs P15.5). P11.9a to P11.12 may run at the
same time in separate worktrees as their "Parallelism" table says (session 102); P11.13 runs
after all of them. P11.14a then P11.14b, and P11.15a to P11.15d in order (the user answered
DECISIONS.md Q-16 as A-18); the two tracks may run at the same time (session 110, "Parallelism
(P11.14 and P11.15)"). Phase 12 (session 118): P12.2 and P12.3 need nothing and touch different
files; P12.4a, P12.4b, P12.5, P12.6, P12.7 and P12.8a run in that order (P12.5 needs P12.4b, P12.6
needs P12.5). Session 128: P12.8b to P12.13 in file order; P12.11 waits for PR-9 and P12.13 for
PR-10 (DECISIONS.md part 3). Session 129 (A-20): PR-9 and PR-10 accepted; P12.10 split into
P12.10a and P12.10b, which stands after P12.11 and needs it; P11.17 and P11.18 added at the end
of Phase 11 (they need nothing and come first in file order). Phase 17 (session 149) needs
Phases 14 to 16 and P12.5; its file order is P17.1 to P17.4, P17.6a, P17.6b, P17.5 (A-22).
P17.6a and P17.6b need nothing from P17.1 to P17.4 and may run beside them in a worktree. Phase 13
(session 158) needs the phases before it only for their code: P13.1 first, P13.2 after it, P13.3
to P13.5 in order, P13.6 after P13.2, P13.7 after P13.4 and P13.6, P13.8 after P13.7; P13.9
after P13.2, then P13.10 and P13.11; P13.12 needs P13.9 (Q-21 was answered yes, A-26) and P13.12b needs P13.12; P13.13
needs P13.4 and P13.9, P13.14 needs P13.2, P13.15 needs P13.5 and P13.20, P13.16 needs P13.2.
Session 159 (A-25): P13.17 after P13.2, then P13.18a, P13.18b (Q-26 was answered yes, A-26), P13.19 and P13.20 in order, and P13.20 also
after P13.5; they stand in the file after P13.12b and before P13.13. P13.21 waits for the tasks
P13.16 writes. Phase 18 (session 220) needs the phases before it only for their code: P18.1 first, then
the steps in file order, each after the user has planned it (A-29); P18.4 and P18.5 may run side
by side; P18.6 is last. Session 221 (A-30): P18.2 is planned, P18.2a to
P18.2e in file order on the branch `p18.2`, each needing P18.1 and the task before it. Session 222
(A-31): P18.3 is planned, P18.3a to P18.3c in file order on the branch `p18.3`; P18.3a needs P18.2e
(the step is built on the `main` that P18.2e leaves, not beside P18.2), each of the others the task
before it. Session 223 (A-32): P18.4 is planned, P18.4a and P18.4b in file order on the branch
`p18.4`; P18.4a needs P18.3c.

---

## Phase 1: Foundations

Byte utilities, then the Lean types and signatures at every crate boundary, before the crates
are implemented.

**How a boundary is written down.** Each signature task creates real, compiling Lean:

1. the data types that cross the boundary, fully defined, with their small methods;
2. a `class` where Rust has a trait (`Matcher`, `Captures`, `Sink`);
3. an `Api.lean` holding configuration structures with rg's defaults and one
   `structure Api` whose fields are the function signatures the crate must provide.

The implementing phase ends by defining `def api : Api := { ... }` from its real functions,
which only compiles if they have the planned signatures. Other code calls the functions
directly; the `Api` value exists as a compile-time contract. No `sorry`, no `opaque`, no
stubs. Changing an `Api.lean` later needs a proposal in DECISIONS.md.

### P1.1 `[x]` Memchr: the hot-primitives module
- Depends on: nothing
- Rust: `memchr-2.8.3/src/memchr.rs`, `src/arch/all/memchr.rs`, `src/memmem/mod.rs`
- Lean: `Leangrep/Memchr.lean`: `memchr`, `memchr2`, `memchr3`, `memrchr`, `memrchr2`,
  `memrchr3` and `memmem` find and rfind over a `ByteArray` range. Plain loops; naive `memmem`.
  This is the one module that may later get `@[extern]` (FFI policy).
- Also: a fixed-seed pseudo-random generator in `Tests/Harness.lean` for property tests.
- Done when: `lake test -- memchr` passes with 0 failed; each of the 8 functions agrees with a
  naive reference written in the test on at least 2,000 generated inputs (haystack lengths 0 to
  64, alphabet of 4 bytes, random sub-ranges), plus empty haystack, empty needle, and needle at
  the first and last position.

### P1.2 `[x]` Bstr: UTF-8 decoding and byte-string helpers
- Depends on: P1.1
- Rust: `bstr-1.13.0/src/utf8.rs`, `src/ext_slice.rs` (only the functions ripgrep calls),
  `src/escape_bytes.rs`
- Lean: `Leangrep/Bstr/Utf8.lean` (decode one scalar forwards and backwards with bstr's rules
  for invalid input, validate, lossy char iteration), `Leangrep/Bstr/ByteSlice.lean` (`find`,
  `rfind`, `find_byte`, `rfind_byte`, `trim`, `trim_start`, `trim_end`, `lines`,
  `lines_with_terminator`, `replace`, `to_str_lossy`), `Leangrep/Bstr/Escape.lean`
  (`escape_bytes`, `unescape_bytes`).
- Done when: `lake test -- bstr` passes with 0 failed and at least 80 checks: the cases of
  `decode_valid`, `decode_invalid`, `decode_lossy`, `decode_last_valid`, `decode_last_invalid`,
  `decode_last_lossy`, `validate_errors` from `utf8.rs`; `escape`, `unescape`, `unescape_weird`
  from `escape_bytes.rs`; the doc examples of each ported `ext_slice.rs` function; and decode
  agrees with `String.fromUTF8?` on the encodings of every scalar value at the 1, 2, 3 and
  4 byte boundaries.

### P1.3 `[x]` Signatures: regex-syntax
- Depends on: nothing
- Rust: `regex-syntax-0.8.11/src/ast/mod.rs` (types), `src/hir/mod.rs` (types),
  `src/error.rs`, builder defaults in `src/ast/parse.rs` and `src/hir/translate.rs`
- Lean: `Leangrep/RegexSyntax/Ast.lean` (every AST type, `Span`, `Position`, `ErrorKind`),
  `Leangrep/RegexSyntax/Hir.lean` (types only: `Hir`, `HirKind`, `Literal`, `Class`,
  `ClassUnicode`, `ClassBytes`, range types, `Look`, `Repetition`, `Capture`, `Dot`,
  `Properties` as a structure), `Leangrep/RegexSyntax/Error.lean`,
  `Leangrep/RegexSyntax/Api.lean` (`ParserConfig`, `TranslatorConfig`, `structure Api`:
  `parse`, `translate`, `escape`, `isMetaCharacter`, `isWordByte`).
- Done when: `lake test -- syntax-types` passes with 0 failed and at least 25 checks: config
  defaults equal the Rust builder defaults (nest limit 250, octal off, unicode on, utf8 on,
  ...); `Look` values equal `Look::as_repr` for all 18 variants; `Span` and `Position`
  ordering and `Span.isOneLine`.
- Note: about 600 lines of type definitions. Split into AST and HIR halves if needed.

### P1.4 `[x]` Signatures: regex-automata
- Depends on: P1.3
- Rust: `regex-automata-0.4.15/src/util/primitives.rs`, `src/util/search.rs`, the public API of
  `src/meta/regex.rs` that `crates/regex` and `crates/globset` call
- Lean: `Leangrep/RegexAutomata/Util/Primitives.lean` (`PatternID`, `StateID`, `SmallIndex`),
  `Leangrep/RegexAutomata/Util/Search.lean` (`Span`, `Match`, `HalfMatch`, `Input` with its
  setters and range validation, `Anchored`, `MatchKind`, `PatternSet`, `MatchError`),
  `Leangrep/RegexAutomata/Api.lean` (`Config`; `structure Api`: build from patterns, from HIR,
  from many; `isMatch`, `find`, `search`, `searchHalf`, `searchCaptures`, `findIter`,
  `capturesLen`, group name to index).
- Done when: `lake test -- automata-types` passes with 0 failed and at least 30 checks ported
  from the doc examples of `Input` (`span`, `range`, `anchored`, `earliest`, `is_done`,
  `is_char_boundary`), `Span`, `Match`, `HalfMatch` and `PatternSet` in `util/search.rs`.

### P1.5 `[x]` Signatures: grep-matcher and grep-regex
- Depends on: P1.4
- Rust: `ripgrep/crates/matcher/src/lib.rs`, `ripgrep/crates/regex/src/config.rs` (the
  `Config` fields), `crates/regex/src/matcher.rs` (the builder's options)
- Lean: `Leangrep/Matcher.lean` (`Match`, `LineTerminator`, `ByteSet`, `LineMatchKind`,
  `class Captures`, `class Matcher` with its required methods, `NoCaptures`),
  `Leangrep/GrepRegex/Api.lean` (`Config` with rg's defaults; `structure Api`: `build`,
  `buildMany`).
- Done when: `lake test -- matcher-types` passes with 0 failed and at least 25 checks on
  `Match` (`new`, `zero`, `offset`, `with_start`, `with_end`, `len`, `is_empty`),
  `LineTerminator` (`byte`, `crlf`, `as_bytes`, `is_suffix`) and `ByteSet` (`add`,
  `add_all`, `remove`, `contains`, `full`), taken from their doc comments and definitions.

### P1.6 `[x]` Signatures: grep-searcher and grep-printer
- Depends on: P1.5
- Rust: `ripgrep/crates/searcher/src/sink.rs`, `searcher/mod.rs` (`Config`, `BinaryDetection`),
  `ripgrep/crates/printer/src/standard.rs` and `summary.rs` (their `Config` structs)
- Lean: `Leangrep/Searcher/Sink.lean` (`SinkMatch`, `SinkContext`, `SinkContextKind`,
  `SinkFinish`, `class Sink` over an arbitrary monad), `Leangrep/Searcher/Api.lean`
  (`Config`, `BinaryDetection`, the reader abstraction, `structure Api`: `searchSlice`,
  `searchReader`), `Leangrep/Printer/Api.lean` (`StandardConfig`, `SummaryConfig`,
  `SummaryKind`, the output-buffer type, `structure Api`).
- Decide and record in DECISIONS.md (as detail under D-005): how a reader is modelled (a
  "read up to n bytes" action in a monad), how printer output is modelled (a byte buffer the IO
  layer flushes), and how sink errors propagate.
- Done when: `lake test -- searcher-types` passes with 0 failed and at least 20 checks: every
  default of the three `Config` structures equals the Rust `Default` impl;
  `BinaryDetection` accessors (`quit_byte`, `convert_byte`); a three-line toy `Sink` instance
  in the test compiles and receives events in a pure state monad.

### P1.7 `[x]` Signatures: globset, ignore, walker
- Depends on: P1.2
- Rust: `ripgrep/crates/globset/src/lib.rs` and `glob.rs` (public API), `crates/ignore/src/lib.rs`
  (`Match`, `Error`), `gitignore.rs`, `overrides.rs`, `types.rs`, `walk.rs` (`WalkBuilder`
  options, `DirEntry`)
- Lean: `Leangrep/Globset/Api.lean` (`GlobOptions`, `Candidate`, `structure Api`),
  `Leangrep/Ignore.lean` (`Match` with `none`, `ignore`, `whitelist` and its combinators,
  `Error`), `Leangrep/Ignore/Api.lean` (`structure Api` for gitignore, overrides, types and
  the directory matcher), `Leangrep/Ignore/IO/Api.lean` (`WalkConfig` with rg's defaults,
  `DirEntry`, the walker signature).
- Done when: `lake test -- ignore-types` passes with 0 failed and at least 20 checks:
  `Match` combinators (`is_none`, `is_ignore`, `is_whitelist`, `invert`, `or`, `map`) as in
  `ignore/src/lib.rs`; `GlobOptions` and `WalkConfig` defaults equal the Rust defaults.

---

## Phase 2: regex-syntax

Tested mainly against golden data from the real crate (DECISIONS.md D-012, TESTING.md).

### P2.1 `[x]` Oracle helper and golden data for syntax
- Depends on: P1.3
- Create `tools/oracle/` (a Cargo project with path dependencies on `reference/` crates) with
  a `syntax` subcommand. Corpus: every regex in `testdata/regex/*.json`, plus the pattern
  strings in the test modules of `regex-syntax/src/ast/parse.rs` and `src/hir/translate.rs`,
  each under several configurations (default; `unicode=false, utf8=false`; case-insensitive;
  multi-line; CRLF; ignore-whitespace; octal). Output `testdata/golden/syntax.jsonl`, one
  record per (pattern, configuration): the AST's `Display` string or the AST `ErrorKind`
  name; the list of AST features used; the HIR's `Display` string (or its length and FNV-1a
  64 hash when longer than 2,000 bytes) or the HIR `ErrorKind` name; the HIR `Properties`.
- Lean: `Tests/Golden.lean` (JSON-lines loader), suites `syntax-ast` and `syntax-hir` that
  load the records and skip them all.
- Done when: `cargo build --offline --locked --manifest-path tools/oracle/Cargo.toml` succeeds;
  `testdata/golden/syntax.jsonl` has at least 2,000 records, at least 100 of them errors;
  `lake test -- syntax` reports 0 failed and prints the number of records loaded.

### P2.2 `[x]` Parser A: primitives, groups, flags; AST printer
- Depends on: P2.1
- Rust: `regex-syntax-0.8.11/src/ast/parse.rs`, `src/ast/print.rs`
- Lean: `Leangrep/RegexSyntax/Ast/Parse.lean`, `Leangrep/RegexSyntax/Ast/Print.lean`.
  Parser state (position, spans, nest limit, capture index), literals and every escape form
  (`\n`, `\x41`, `\x{1F600}`, `\u`, `\U`, octal when enabled, escaped punctuation, errors for
  back-references and look-around), `.`, `^`, `$`, `\A`, `\z`, `\b`, `\B`, `\b{start}`,
  `\b{end}`, `\b{start-half}`, `\b{end-half}`, `\<`, `\>`, concatenation, alternation, groups
  (numbered, `(?P<n>..)`, `(?<n>..)`, `(?:..)`, `(?flags:..)`), flag groups `(?flags)`. The
  whole AST printer.
- Done when: `lake test -- syntax-ast` passes with 0 failed: every golden record whose features
  are within {empty, literal, dot, assertion, concat, alternation, group, flags} prints the
  same AST string or reports the same error kind; at least 300 such records pass; records
  with other features are skipped.
- Note (session 8): the nest limit and `x`-mode spacing were ported here too, since records in
  this feature set need them; capture names need Rust's `char::is_alphabetic`, so
  `scripts/gen-unicode-tables.py` and three tables were started here (see P2.7).

### P2.3 `[x]` Parser B: repetition
- Depends on: P2.2
- `?`, `*`, `+`, lazy forms, `{n}`, `{n,}`, `{n,m}`, and their errors (missing operand,
  unclosed or invalid counts).
- Done when: `lake test -- syntax-ast` passes with 0 failed with feature `repetition` added to
  the supported set; at least 500 records pass.

### P2.4 `[x]` Parser C: character classes
- Depends on: P2.3
- Perl classes (`\d \s \w` and negations), Unicode classes (`\pL`, `\p{Greek}`,
  `\p{sc=Greek}`, `\p{gc:L}`, `\p{name!=value}`, `\P`), bracketed classes (ranges, negation,
  a leading `]`, escapes, nesting, `[[:alpha:]]`, and the set operators `&&`, `--`, `~~`).
- Done when: `lake test -- syntax-ast` passes with 0 failed with the class features added; at
  least 1,200 records pass.

### P2.5 `[x]` Parser D: `x` flag, remaining errors
- Depends on: P2.4
- Whitespace and comments under the `x` flag everywhere they may appear, duplicate capture
  names, nest limit exceeded, flag errors, every remaining `ErrorKind`.
- Done when: `lake test -- syntax-ast` passes with 0 failed and **0 skipped**.
- Note (session 8): `bump_space`, comments and the nest limit exist since P2.2; adding
  `ignore-whitespace` to `astSupported` then made all 4,411 records without repetition or
  classes agree. What remains is checking the `x` paths inside repetition and classes.
- Note (session 10): with `ignore-whitespace` also in `astSupported` after P2.4, all 12,504
  records agree and nothing is skipped. `peek_space` (only reached under `x`) is ported with
  Rust's quirk: `\n` is whitespace, so a comment never ends there.

### P2.6 `[x]` Interval sets and classes
- Depends on: P1.3
- Rust: `regex-syntax-0.8.11/src/hir/interval.rs`, the class methods in `src/hir/mod.rs`
- Lean: `Leangrep/RegexSyntax/Hir/Interval.lean` (canonicalise, union, intersect, difference,
  symmetric difference, negate), class methods in `Leangrep/RegexSyntax/Hir.lean` (case
  folding takes the fold table as a parameter until P2.7).
- Done when: `lake test -- syntax-interval` passes with 0 failed: the cases of the 14
  `class_*` tests in `hir/mod.rs` that do not involve case folding (at least 80 checks), and all five set
  operations agree with a bitmap model on at least 500 generated interval sets over the
  universe 0 to 63.

### P2.7 `[x]` Unicode tables A: generator, Perl classes, case folding
- Depends on: P2.6
- Rust: `regex-syntax-0.8.11/src/unicode_tables/*.rs`, `src/unicode.rs`
- Add `scripts/gen-unicode-tables.py` (Rust table sources to compact text files plus a manifest
  of table names and entry counts). Lean: `Leangrep/RegexSyntax/UnicodeTables.lean`
  (`include_str` and decode, D-007), `Leangrep/RegexSyntax/Unicode.lean` (`perl_word`,
  `perl_space`, `perl_digit`, `SimpleCaseFolder`, `is_word_character`).
- Done when: `lake test -- syntax-unicode` passes with 0 failed: every decoded table has the
  entry count in the manifest; the cases of `simple_fold_k`, `simple_fold_a`,
  `range_contains`, `regression_466` from `unicode.rs`; the case-folding cases of
  `class_case_fold_unicode` and `class_case_fold_bytes` from `hir/mod.rs`; at least 40 checks.
- Note (session 8): the script and `UnicodeTables.lean` exist with three tables (`ALPHABETIC`,
  `WHITE_SPACE`, `NUMBER`, one `<file>_<const>.txt` per table, and a hash stamp in the module
  because Lake does not track `include_str` files); extend its `TABLES` list, add
  the manifest, and decide whether decoding should wait for first use (now it is at module
  initialisation).
- Note (session 12): `class_case_fold_bytes` already runs in `syntax-interval` (byte folding
  needs no table). What remains is `ClassUnicodeRange`'s range folder (Rust's
  `Interval::case_fold_simple` with `SimpleCaseFolder`), passed to
  `IntervalSet.caseFoldSimple`, and `ClassUnicode.caseFoldSimple` and `Class.caseFoldSimple`
  built on it.
- Note (session 13): the generator now writes every table regex-syntax compiles by default
  (one file per Rust module, plus `manifest.txt`), and each module is decoded at its first use
  (a top-level `Thunk`). `regression_466` needs `ClassQuery::canonicalize`, so the name
  lookups under it, `symbolic_name_normalize`, `sym_normalize` and `valid_utf8_symbolic` were
  ported here too.

### P2.8 `[x]` Unicode tables B: property lookup
- Depends on: P2.7, P2.1
- General categories, scripts, script extensions, ages, boolean properties, and the three
  break properties; loose name matching (`symbolic_name_normalize`); `ClassQuery` resolution
  including `Any`, `ASCII`, `Assigned`.
- Add an `unicode-class` subcommand to `tools/oracle`: for every property name and value in
  `property_names.rs` and `property_values.rs`, in several spellings, the class's range count
  and hash, or the error. Output `testdata/golden/unicode-class.jsonl`.
- Done when: `lake test -- syntax-unicode` passes with 0 failed and 0 skipped over every golden
  query (at least 600), plus the cases of `sym_normalize` and `valid_utf8_symbolic`.
- Note (session 13): every table is generated and decoded already (`UnicodeTables.lean`), and
  `Unicode.lean` has `ClassQuery.canonicalize` with the name lookups, `symbolicNameNormalize`,
  `propertySet`, and the `sym_normalize` and `valid_utf8_symbolic` checks. What remains is
  `class` and its helpers (`gencat`, `script`, `script_extension`, `bool_property`, `ages`,
  `gcb`, `wb`, `sb`), and the oracle subcommand with its golden data.

### P2.9 `[x]` HIR constructors and printer
- Depends on: P2.6
- Rust: `regex-syntax-0.8.11/src/hir/mod.rs` (constructors), `src/hir/print.rs`
- Lean: smart constructors in `Hir.lean` (`empty`, `fail`, `literal`, `class`, `look`,
  `repetition`, `capture`, `concat`, `alternation`, `dot`, with the same simplifications:
  flattening, literal merging, class lifting, common prefix and suffix lifting),
  `Leangrep/RegexSyntax/Hir/Print.lean`.
- Done when: `lake test -- syntax-hir-build` passes with 0 failed and at least 40 checks:
  HIR values built by hand print to the strings expected by the 10 tests in `hir/print.rs`,
  plus one check per simplification rule.
- Note (session 15): regex-syntax 0.8.11 lifts only a common prefix (`lift_common_prefix`);
  there is no suffix lifting to port.

### P2.10 `[x]` HIR properties
- Depends on: P2.9
- `Properties` for every constructor: minimum and maximum length, look sets (overall, prefix,
  suffix, and the `_any` variants), `utf8`, capture counts, `literal`, `alternation_literal`.
- Done when: `lake test -- syntax-hir-build` passes with 0 failed and at least 40 more checks,
  one or more per property per constructor.
- Note (session 15): the smart constructors call the `Properties` constructors (`repetition`
  reads the sub-expression's `maximum_len`), so all of them (`empty`, `literal` as
  `ofLiteral`, `class`, `look`, `repetition`, `capture`, `concat`, `alternation`, `union`) were
  ported in P2.9, with Rust's saturating and checked `usize` arithmetic. What remains is the
  checks.
- Note (session 16): the expected values come from the golden data, not from reading the Rust
  code: HIRs built by hand for 66 patterns of `syntax.jsonl` (15 patterns were added to the
  corpus for this task) must print as the record's HIR and match each of its 12 properties.

### P2.11 `[x]` Translator A: everything except classes
- Depends on: P2.5, P2.7, P2.10
- Rust: `regex-syntax-0.8.11/src/hir/translate.rs`
- Lean: `Leangrep/RegexSyntax/Hir/Translate.lean`: flag scoping, literals in Unicode and byte
  mode, the `utf8` check, `.` under every flag combination, assertions to `Look` (multi-line,
  CRLF, ASCII or Unicode word boundaries), groups, repetition (`swap_greed`), concatenation,
  alternation, case-insensitive literals.
- Done when: `lake test -- syntax-hir` passes with 0 failed: every golden record without class
  features has the same HIR string (or hash), the same properties, or the same error kind; at
  least 400 records pass; the rest are skipped.
- Note (session 17): the class code of `translate.rs` is a few short functions over parts
  already ported (`Unicode.class`, the Perl and case-folding classes, interval sets), so the
  whole file was ported at once, and every `syntax.jsonl` record with an HIR agrees, classes
  included: `syntax-hir` skips nothing.

### P2.12 `[x]` Translator B: classes; finish regex-syntax
- Depends on: P2.11, P2.8
- Perl, ASCII and Unicode classes in both modes, bracketed classes with nested set operations,
  negation, case folding, the class errors. Also `regex-syntax-0.8.11/src/parser.rs` and the
  `escape`, `escape_into`, `is_meta_character` functions of `src/lib.rs`. Define
  `RegexSyntax.api : Api`.
- Done when: `lake test -- syntax` passes with 0 failed and **0 skipped** in both `syntax-ast`
  and `syntax-hir`; `RegexSyntax.api` compiles.
- Note (session 17): the class translation is in `Hir/Translate.lean` since P2.11 and both
  suites already pass with 0 skipped. What remains is `parser.rs`, `escape`, `escape_into`,
  `is_meta_character`, and `RegexSyntax.api`.
- Note (session 18): `parser.rs` is `Leangrep/RegexSyntax/Parser.lean`; `escape`,
  `escape_into` and `api` are in the crate root `Leangrep/RegexSyntax.lean`
  (`is_meta_character` was already in `Ast/Parse.lean`). `syntax-hir` now goes through
  `Parser.parse`, and `syntax-types` runs the `lib.rs` tests through `api`.

### P2.13 `[x]` UTF-8 sequences
- Depends on: P1.2
- Rust: `regex-syntax-0.8.11/src/utf8.rs`
- Lean: `Leangrep/RegexSyntax/Utf8.lean` (`Utf8Sequences`, `Utf8Sequence`, `Utf8Range`).
- Done when: `lake test -- syntax-utf8` passes with 0 failed: the 4 tests of `utf8.rs`
  (`codepoints_no_surrogates`, `single_codepoint_one_sequence`, `bmp`, `reverse`), and for at
  least 200 scalar ranges (fixed seed plus every encoding-length boundary) a scalar's UTF-8
  encoding matches some produced sequence exactly when the scalar is in the range.

---

## Phase 3: regex engine

### P3.1 `[x]` The TOML suite runner
- Depends on: P1.4
- Lean: replace the scaffold in `Tests/RegexSuite.lean` (design in TESTING.md): decode every
  record, expand each test into `is_match`, `find`, `captures` as
  `regex-automata/tests/nfa/thompson/pikevm/suite.rs` does, compare as `regex-test` does, and
  take the engine as a value so several engines can be registered. No engine yet.
- Done when: `lake test -- regex` reports 0 failed and "1175 decoded"; and a self-check with a
  hand-written engine that answers three fixed tests proves the comparison catches a wrong
  span, a wrong capture group and a wrong match count (at least 6 checks).

### P3.2 `[x]` Look-around A: ASCII and line assertions
- Depends on: P1.4, P1.2
- Rust: `regex-automata-0.4.15/src/util/look.rs`
- Lean: `Leangrep/RegexAutomata/Util/Look.lean`: `LookSet`, `LookMatcher` with a configurable
  line terminator, and the 12 non-Unicode assertions.
- Done when: `lake test -- automata-look` passes with 0 failed with every assertion of these
  tests ported: `look_matches_start_line`, `look_matches_end_line`, `look_matches_start_text`,
  `look_matches_end_text`, `look_matches_word_ascii`, `look_matches_word_ascii_negate`,
  `look_matches_word_start_ascii`, `look_matches_word_end_ascii`,
  `look_matches_word_start_half_ascii`, `look_matches_word_end_half_ascii`, `look_set`,
  `look_set_iter`.

### P3.3 `[x]` Look-around B: Unicode word boundaries
- Depends on: P3.2, P2.7
- The 6 Unicode word assertions, using the `perl_word` table and forward and backward UTF-8
  decoding (`util/utf8.rs`).
- Done when: `lake test -- automata-look` passes with 0 failed with every assertion of
  `look_matches_word_unicode`, `look_matches_word_unicode_negate`,
  `look_matches_word_start_unicode`, `look_matches_word_end_unicode`,
  `look_matches_word_start_half_unicode`, `look_matches_word_end_half_unicode` ported.
- Note (session 21): the six functions exist in `Util/Look.lean` as stubs returning `false`
  (`isWordUnicode`, `isWordUnicodeNegate`, `isWordStartUnicode`, `isWordEndUnicode`,
  `isWordStartHalfUnicode`, `isWordEndHalfUnicode`), already dispatched by `matches`; replace
  their bodies with Rust's, using `RegexSyntax.Unicode.isWordCharacter` and the `decode` and
  `decode_last` of `util/utf8.rs`. `Look` and `LookSet` are regex-syntax's `Hir.Look` and
  `Hir.LookSet` (module header).

### P3.4 `[x]` Capture groups
- Depends on: P1.4
- Rust: `regex-automata-0.4.15/src/util/captures.rs`
- Lean: `Leangrep/RegexAutomata/Util/Captures.lean`: `GroupInfo` (slot layout, name and index
  lookup, per-pattern group counts, its error cases) and `Captures`.
- Done when: `lake test -- automata-captures` passes with 0 failed and at least 50 checks
  ported from the doc examples in `captures.rs`.

### P3.5 `[x]` NFA and builder
- Depends on: P3.4, P3.2
- Rust: `regex-automata-0.4.15/src/nfa/thompson/nfa.rs`, `builder.rs`, `error.rs`
- Lean: `Leangrep/RegexAutomata/Nfa/Thompson/Nfa.lean` (states `ByteRange`, `Sparse`, `Look`,
  `Union`, `BinaryUnion`, `Capture`, `Fail`, `Match`; `Dense` is never built, so leave it
  out), `Builder.lean` (adding and patching states, pattern starts, captures, removal of
  empty states, size limit), `Error.lean`.
- Done when: `lake test -- automata-nfa` passes with 0 failed and at least 30 checks: NFAs
  built through the builder list the expected states, following the doc examples in
  `builder.rs` and the `always_match` and `never_match` tests of `nfa.rs`.

### P3.6a `[x]` Compiler A: literals, classes of bytes, looks, captures, alternation
- Depends on: P3.5, P2.12
- Rust: `regex-automata-0.4.15/src/nfa/thompson/compiler.rs`
- Lean: `Leangrep/RegexAutomata/Nfa/Thompson/Compiler.lean`: configuration (forward only),
  multi-pattern compilation, the unanchored prefix, and every HIR kind except repetition and
  Unicode classes. No literal trie.
- Done when: `lake test -- automata-nfa` passes with 0 failed with these `compiler.rs` tests
  ported with their exact expected state lists: `compile_unanchored_prefix`,
  `compile_no_unanchored_prefix_with_start_anchor`,
  `compile_yes_unanchored_prefix_with_end_anchor`, `compile_empty`, `compile_literal`,
  `compile_class_ascii`, `compile_group`, `compile_alternation`,
  `compile_many_start_pattern`, `empty_class_bytes`, `compile_captures_all`,
  `compile_captures_implicit`, `compile_captures_none`.
- Note (session 25, split from P3.6 by rule 7): this line's tests need more than the text
  above says. The unanchored prefix is `c_at_least`, and `compile_group` has `ab+`, so all of
  `c_repetition` was ported here (P3.7 keeps its checks). `compile_alternation`'s `ab|cd`
  only gets its expected states from `literal_trie.rs` (all-literal alternations), so
  `Nfa/Thompson/LiteralTrie.lean` was ported, with its `zap` and `maker` tests; no decision
  excludes it, and it is what keeps `rg -e a -e b` from one union per pattern. A non-ASCII
  Unicode class compiles to the naive automaton (a STUB until P3.8). `compile_non_binary_union`
  compiles a reverse NFA, which D-006 skips: it moved to P3.6b, then to P11.16 (A-9).

### P3.6b Compiler A, reverse: moved to P11.16, then to P14.1
- The user's answer A-9 (DECISIONS.md): the three reverse tests stay as skipped tests in
  `automata-nfa` (3 skips allowed there until then), and the reverse compiler path is ported
  after the first usable version. Session 80 made P11.16 the first task of Phase 14 (A-12):
  see P14.1. Older notes, PROGRESS.md entries and code comments that say P11.16 mean P14.1.

### P3.7 `[x]` Compiler B: repetition
- Depends on: P3.6a
- `c_repetition` and its helpers for every bound, greedy and lazy.
- Done when: `lake test -- automata-nfa` passes with 0 failed with `compile_repetition` ported,
  plus at least 12 checks of state lists for `a?`, `a??`, `a*`, `a*?`, `a+`, `a+?`, `a{2}`,
  `a{2,}`, `a{2,3}`, `a{0}`, `(?:)*`, `(a*)*`, with expected lists taken from the oracle helper
  (add a `nfa` subcommand printing the NFA's `Debug` form).
- Note (session 25): `c_repetition`, `c_bounded`, `c_at_least`, `c_zero_or_one` and
  `c_exactly` are in `Compiler.lean`, and `compile_repetition` passes. Two oracle cases in
  `compileOracle` cover `a*?`, `x{2,3}` and `(a*)*?`, from a throwaway program. What remains
  is the `nfa` subcommand of `tools/oracle` (Rust's `Debug` adds a "transition equivalence
  classes" line that `NFA.toDebug` leaves out: drop it) and the 12 checks.

### P3.8 `[x]` Compiler C: Unicode classes
- Depends on: P3.7, P2.13
- Rust: the `Utf8Compiler` in `compiler.rs`, `regex-automata-0.4.15/src/nfa/thompson/map.rs`
- Lean: `Leangrep/RegexAutomata/Nfa/Thompson/Map.lean`; forward UTF-8 automaton construction
  with suffix sharing.
- Done when: `lake test -- automata-nfa` passes with 0 failed: `compile_class_unicode` and
  `empty_class_unicode` ported; and for at least 50 classes (among them `\p{Greek}`, `[α-ω]`,
  `\w`, `[^a]`, `.`, `\p{Any}`) a small NFA simulator in the test accepts the UTF-8 encoding
  of a scalar exactly when the scalar is in the class, for every scalar at a range boundary
  and 2,000 sampled scalars.
- Note (session 25): `empty_class_unicode` already passes (an empty class is a byte class). A
  non-ASCII class goes through the `STUB` branch of `cUnicodeClass` (Rust's commented-out
  naive automaton); replace it with the `Utf8Compiler`. The `nfa_size_limit` doc example of
  `compiler.rs` (`\w{20}` fails at 300,000 bytes, builds at 500,000) needs the real one too.

### P3.9 `[x]` PikeVM A: one search
- Depends on: P3.8, P3.3, P3.1
- Rust: `regex-automata-0.4.15/src/nfa/thompson/pikevm.rs`, `src/util/sparse_set.rs`
- Lean: `Leangrep/RegexAutomata/Nfa/Thompson/PikeVM.lean`, `Util/SparseSet.lean`: the
  search loop with capture slots, leftmost-first priority, anchored and unanchored starts,
  look-around; `isMatch`, `find`, `captures` for a single search.
- Done when: `lake test -- regex` passes with 0 failed for engine `pikevm` in first-match mode
  (compare `is_match`, and the first match and its captures against the first expected one)
  over every single-pattern, leftmost-first, leftmost-search test; at least 900 tests run;
  other tests are skipped.
- Note (session 28): `Util/Empty.lean` (`skip_splits_fwd`) was ported here, since a single
  search in UTF-8 mode needs it; P3.10 only uses it. The engine's `firstOnly` flag and its
  three skip reasons in `Tests/RegexSuite.lean` are what P3.10 removes (TESTING.md, section 2).

### P3.10 `[x]` PikeVM B: iteration and the remaining search modes
- Depends on: P3.9
- Rust: `regex-automata-0.4.15/src/util/iter.rs`, `src/util/empty.rs`, rest of `pikevm.rs`
- Lean: `Util/Iter.lean`, `Util/Empty.lean`: iteration past empty matches, the UTF-8 rule for
  empty matches, earliest search, `MatchKind.all`, multiple patterns, haystack bounds.
- Done when: `lake test -- regex` passes with 0 failed for engine `pikevm` over all 1,098 tests
  that are neither `search-kind = "overlapping"` nor `match-kind = "leftmost-longest"`, in all
  three expansions; the 5 `compiles = false` tests fail to compile; the only skips are those
  two categories (77 tests). A test skipped for run time must be named in PROGRESS.md.
- Note (session 29): `which_overlapping_matches` was not ported: the line lets overlapping
  tests stay skipped, and nothing in ripgrep searches for overlapping matches. Port it with
  `TestResult::which` in the runner if a later task needs it.

### P3.11 `[x]` The `meta` facade; finish regex-automata
- Depends on: P3.10
- Rust: `regex-automata-0.4.15/src/meta/regex.rs`, `meta/strategy.rs` (the `Core` path only),
  `meta/error.rs`, `src/util/syntax.rs`
- Lean: `Leangrep/RegexAutomata/Meta/Regex.lean`, `Meta/Strategy.lean`, `Meta/Error.lean`,
  `Util/Syntax.lean`. Builder from patterns and from HIR, the configuration (DFA knobs
  accepted and ignored), every operation in `RegexAutomata.Api`. Define
  `RegexAutomata.api : Api`.
- Done when: `lake test -- regex` passes with 0 failed for a second engine `meta` over the same
  tests as P3.10 (as `regex-automata/tests/meta/suite.rs` does); `RegexAutomata.api`
  compiles; at least 10 checks from the doc examples of `meta/regex.rs` (`search_half`,
  `utf8_empty`, captures by name).
- Note (session 30): the doc checks are suite `automata-meta`. The `nfa_size_limit` example
  (`\pL` fails at 20 KiB) fails in Rust only through the reverse NFA built for the lazy DFA
  (D-006); the check uses Rust's answer with `hybrid(false).dfa(false)` instead.

---

## Phase 4: Matcher

### P4.1 `[x]` grep-matcher
- Depends on: P3.11, P1.5
- Rust: `ripgrep/crates/matcher/src/lib.rs`, `src/interpolate.rs`, `tests/`
- Lean: default methods of `Matcher` in `Leangrep/Matcher.lean`,
  `Leangrep/Matcher/Interpolate.lean`.
- Done when: `lake test -- matcher` passes with 0 failed: the 10 tests of
  `crates/matcher/tests/test_matcher.rs` (`find`, `find_iter`, `try_find_iter`,
  `shortest_match`, `captures`, `captures_iter`, `try_captures_iter`, `no_captures`,
  `replace`, `replace_with_captures`) over a test matcher built on the `meta` facade, and all
  27 `find!` and `interp!` cases of `interpolate.rs`.

### P4.2 `[x]` grep-regex internals
- Depends on: P3.11
- Rust: `ripgrep/crates/regex/src/ast.rs`, `strip.rs`, `ban.rs`, `non_matching.rs`,
  `error.rs`, `config.rs`
- Lean: `Leangrep/GrepRegex/Ast.lean`, `Strip.lean`, `Ban.lean`, `NonMatching.lean`,
  `Error.lean`, `Config.lean` (`ConfiguredHIR`: fixed-string fast path, joining patterns,
  smart case, `into_word`, `into_whole_line`, line-terminator stripping, `to_regex`).
- Done when: `lake test -- grep-regex` passes with 0 failed: every assertion of `various` in
  `ast.rs`, `strip.rs` and `ban.rs` and of `dot`, `literal`, `anchor` in `non_matching.rs`;
  at least 15 checks on `ConfiguredHIR` (smart case on and off, fixed strings with
  metacharacters, a pattern containing the line terminator is an error).
- Note (session 32): `is_fixed_strings` skips the parser for a pattern with no meta
  character, so `ignore_whitespace` does not apply to `a b` (Rust does the same; rg has no flag
  that sets it). A one-element class becomes a literal in `Hir.class`, so strip's empty-class
  error is tested on hand-built HIRs.

### P4.3 `[x]` RegexMatcher; finish grep-regex
- Depends on: P4.1, P4.2
- Rust: `ripgrep/crates/regex/src/matcher.rs`
- Lean: `Leangrep/GrepRegex/Matcher.lean`: the builder, the `Matcher` and `Captures`
  instances. `find_candidate_line` returns a confirmed match (no inner-literal fast path).
  Define `GrepRegex.api : Api`.
- Done when: `lake test -- grep-regex` passes with 0 failed: the tests `word`,
  `line_terminator`, `line_terminator_error`, `line_terminator_crlf`, `case_smart` of
  `matcher.rs`, and at least 20 checks across the builder's options.
- Note (session 33): setters that assign one `Config` field are field updates
  (`{ config.word := true }`); `line_terminator` and `crlf` are ported. No `fast_line_regex`,
  so `find_candidate_line` is `Matcher`'s default. `candidate_lines` is `#[ignore]` in Rust
  (inner literals) and is not ported.

---

## Phase 5: Searcher

### P5.1 `[x]` Lines
- Depends on: P1.5, P1.1
- Rust: `ripgrep/crates/searcher/src/lines.rs`
- Lean: `Leangrep/Searcher/Lines.lean`.
- Done when: `lake test -- searcher-lines` passes with 0 failed with all 10 tests of
  `lines.rs` ported.

### P5.2 `[x]` Searcher test rig
- Depends on: P1.6, P4.3
- Rust: `ripgrep/crates/searcher/src/testutil.rs`
- Lean: `Tests/SearcherUtil.lean`: `KitchenSink` (prints every sink event in the Rust tests'
  text format) and `SearcherTester` (runs one configuration through every available strategy
  and compares with expected text). No strategies yet.
- Done when: `lake test -- searcher` passes with 0 failed: a fake searcher that emits fixed
  events makes `KitchenSink` produce the expected text of `basic1` in
  `searcher/glue.rs`, and a deliberately wrong event is reported as a failure (at least
  4 checks).
- Note (session 75, P10R.10): the rig's own checks are suite `searcher-util`
  (`Tests/Main.lean`), which runs under the prefix `searcher`.

### P5.3 `[x]` Core search loop on slices
- Depends on: P5.2, P5.1
- Rust: `ripgrep/crates/searcher/src/searcher/core.rs`, `glue.rs` (`SliceByLine`)
- Lean: `Leangrep/Searcher/Core.lean`, `Leangrep/Searcher/Glue.lean`: positions and line
  counting, the fast candidate path and the line-by-line path, invert, maximum match count,
  begin and finish.
- Done when: `lake test -- searcher` passes with 0 failed with these `glue.rs` tests through the
  slice strategy: `basic1` to `basic4`, `invert1`, `line_number1`, `line_number_invert1`,
  `empty_line1` to `empty_line6`, `big1`, `regression_2260`.
- Note (session 36): each test's multi-line configurations (`multiline-*` of `testutil.rs`)
  need the `MultiLine` strategy, so the slice strategy counts them as skipped (44 in
  `searcher-glue`) until P11.6. All of `core.rs` except the multi-line-only `find` and
  `matched` was ported here, so P5.4 and P5.5 are mostly its tests.

### P5.4 `[x]` Context and passthru
- Depends on: P5.3
- Before and after context, context breaks, passthru, context under invert.
- Done when: `lake test -- searcher` passes with 0 failed with `context_sherlock1` to
  `context_sherlock6`, `context_sherlock_invert1`, `context_sherlock_invert2`,
  `context_code1` to `context_code3`, `passthru_sherlock1`, `passthru_sherlock_invert1`
  through the slice strategy.

### P5.5 `[x]` Binary detection on slices
- Depends on: P5.4
- `BinaryDetection` none, quit and convert in the core; the binary offset in `SinkFinish`.
- Done when: `lake test -- searcher` passes with 0 failed with `binary1` to `binary4` through
  the slice strategy.

### P5.6 `[x]` Line buffer
- Depends on: P1.6
- Rust: `ripgrep/crates/searcher/src/line_buffer.rs`
- Lean: `Leangrep/Searcher/LineBuffer.lean`: the rolling buffer, filled through the reader
  abstraction of P1.6, with binary detection while filling and growth for long lines.
- Done when: `lake test -- searcher-linebuffer` passes with 0 failed with all 21 tests of
  `line_buffer.rs` ported, over an in-memory reader.

### P5.7 `[x]` Reader strategy and the Searcher API; finish grep-searcher (core)
- Depends on: P5.5, P5.6
- Rust: `glue.rs` (`ReadByLine`), `ripgrep/crates/searcher/src/searcher/mod.rs`
- Lean: `Leangrep/Searcher.lean`, the crate root (configuration checks, `searchSlice`,
  `searchReader`, UTF-8 BOM stripping; not `Searcher/Searcher.lean`, which `Sink.lean`
  imports, DECISIONS.md D-005), `Leangrep/Searcher/IO.lean` (search a path or a file
  handle). Define `Searcher.api : Api`.
- Done when: `lake test -- searcher` passes with 0 failed with every test from P5.3 to P5.5
  now also run through the reader strategy at the default and at a minimal buffer capacity;
  `config_error_line_terminator` and the UTF-8 part of `uft8_bom_sniffing` from
  `searcher/mod.rs`; and 3 checks that search a temporary file through `Searcher/IO.lean`.
  Remaining skips: `multi_line_overlap1`, `multi_line_overlap2`, `big_error_multi_line`
  (multi-line, Phase 11); the 284 `multiline-*` configurations of `testutil.rs`'s
  `SearcherTester` in `searcher-glue` (142 configurations, each through the reader and the
  slice strategy; P11.6 runs them); and `config_error_heap_limit`, `big_error_one_line` if
  the heap limit is left out (say so in PROGRESS.md).
- Note (session 40): the heap limit is ported, so `config_error_heap_limit` and
  `big_error_one_line` pass; the only skips are the three multi-line tests and the
  `multiline-*` configurations (P11.6).
- Amended (session 73, P10R.8, under A-10): the line allowed 3 named skips and
  `searcher-glue` has 287. The other 284 are now named in it; P11.6 must end with 0.
- Note (session 75, P10R.10): the `searcher/mod.rs` tests and the three `Searcher/IO.lean`
  checks are suite `searcher-mod` (`Tests/Main.lean`), which runs under the prefix
  `searcher`.

---

## Phase 6: Printer

### P6.1 `[x]` Printer plumbing
- Depends on: P1.6, P4.3
- Rust: `ripgrep/crates/printer/src/util.rs`, `path.rs`, `counter.rs`
- Lean: `Leangrep/Printer/Util.lean` (`Sunk`, `find_iter_at_in_context`, trimming, decimal
  formatting), `Leangrep/Printer/Path.lean`, `Leangrep/Printer/Counter.lean`, the plain
  (no colour) output buffer.
- Done when: `lake test -- printer-util` passes with 0 failed and at least 20 checks:
  `custom_decimal_format`; `find_iter_at_in_context` with a look-around pattern at a line
  end, with and without a line terminator; trimming functions; path with a custom separator.

### P6.2 `[x]` Standard printer A: matching lines
- Depends on: P6.1, P5.7
- Rust: `ripgrep/crates/printer/src/standard.rs`
- Lean: `Leangrep/Printer/Standard.lean`: the builder with core options, and the sink for
  single-line matches: path, line number, column and separators; heading and inline layouts.
- Done when: `lake test -- printer-standard` passes with 0 failed with these `standard.rs`
  tests ported: `reports_match`, `path`, `separator_field`, `separator_path`,
  `path_terminator`, `heading`, `no_heading`, `no_heading_multiple`, `heading_multiple`,
  `line_number`, `column_number`.

### P6.3 `[x]` Standard printer B: context, only-matching, binary messages
- Depends on: P6.2
- Context lines and breaks, `-o`, the interplay with the match limit, and the "binary file
  matches" messages written when a search finishes.
- Done when: `lake test -- printer-standard` passes with 0 failed with `reports_binary`,
  `context_break`, `context_break_multiple_no_heading`, `context_break_multiple_heading`,
  `max_matches`, `max_matches_context`, `max_matches_context_invert`, `only_matching`,
  `invert`, `invert_context` ported, plus every other single-line `standard.rs` test whose
  options are core tier (list the ones left for Phase 11 in PROGRESS.md).

### P6.4 `[x]` Summary printer
- Depends on: P6.1, P5.7
- Rust: `ripgrep/crates/printer/src/summary.rs`
- Lean: `Leangrep/Printer/Summary.lean`. Define `Printer.api : Api`.
- Done when: `lake test -- printer-summary` passes with 0 failed with the 18 tests of
  `summary.rs` ported, except `quiet_with_stats` (stats, Phase 11).

### P6.5 `[x]` Thin end-to-end slice (temporary)
- Depends on: P6.3, P6.4
- `Main.lean` accepts exactly `leangrep [-n] [-c] [-i] PATTERN FILE...` plus the harness flags
  `-j1 --no-mmap`, and wires matcher, searcher and printer with rg's defaults for explicit
  files and a non-terminal stdout. Listed as a stub in PROGRESS.md; Phase 9 replaces it.
- Add `testdata/diff/slice.sh`: at least 25 cases over the text files of the `tree` fixture
  (one file, several files, `-n`, `-c`, `-i`, no match, bad pattern, missing file).
- Done when: `scripts/difftest.sh testdata/diff/slice.sh` prints `0 failed`.
- Purpose: the first comparison against real rg, 12 tasks before the full CLI.

---

## Phase 7: globset

### P7.1 `[x]` Glob parsing and translation to regex
- Depends on: P1.7, P2.12
- Rust: `ripgrep/crates/globset/src/glob.rs`
- Lean: `Leangrep/Globset/Glob.lean`: tokens, the parser with its four options, errors, and
  the regex string.
- Done when: `lake test -- glob` passes with 0 failed with all 33 `syntax!`, 10 `syntaxerr!`
  and 50 `toregex!` cases of `glob.rs` ported.

### P7.2 `[x]` Glob matching and sets; finish globset
- Depends on: P7.1, P3.11
- Rust: `glob.rs` (`GlobMatcher`), `ripgrep/crates/globset/src/lib.rs`, `pathutil.rs`
- Lean: `Leangrep/Globset.lean`, `Leangrep/Globset/Pathutil.lean`. Regex strategy only; a set
  matches by trying each glob. Mark with `-- ponytail: one regex per glob, linear in the
  number of globs; strategies in Phase 12`. Define `Globset.api : Api`.
- Add a `glob` subcommand to `tools/oracle` and `testdata/golden/glob.jsonl`: for a corpus of
  (glob, options, path), whether it matches. Corpus: every glob in the `matches!` and
  `nmatches!` cases and every gitignore line in ripgrep's tests, against at least 60 paths.
- Done when: `lake test -- glob` passes with 0 failed with all 89 `matches!` and 39
  `nmatches!` cases, the 15 `name!`, `ext!` and `normalize!` cases of `pathutil.rs`, the tests
  `set_works`, `empty_set_works`, `default_set_is_empty_works`, `escape`,
  `set_does_not_remember` of `lib.rs`, and every record of `glob.jsonl` (876 records; at
  least 100,000 (glob, options, path) checks).
- Note (session 47): the Rust counts include `#[cfg(not(unix))]` variants, which D-014 rules
  out: `matchslash2`, `matchslash5` and `normal3`, `normal4` exist in both a Unix and a
  Windows form, and `matchbackslash8` is Windows only. On Linux that leaves 87 `matches!`, 38
  `nmatches!` and 13 pathutil cases; all are ported. A `glob.jsonl` record is one (glob,
  options) pair with one bit per path, so "records" are counted as (glob, options, path)
  checks: 118,461.
- Amended (session 73, P10R.8, under A-10): the line asked for "at least 3,000" records of a
  file that has 876. The floor is now in checks, and `Tests/Glob.lean` enforces it.

---

## Phase 8: ignore and walker

### P8.1 `[x]` Gitignore matcher
- Depends on: P7.2, P1.7
- Rust: `ripgrep/crates/ignore/src/gitignore.rs`, `pathutil.rs`, `crates/ignore/tests/`
- Lean: `Leangrep/Ignore/Gitignore.lean` (pure: takes the root and the file's text),
  `Leangrep/Ignore/Pathutil.lean`.
- Done when: `lake test -- gitignore` passes with 0 failed with all 45 `ignored!` and 22
  `not_ignored!` cases, `regression_106` and `case_insensitive` of `gitignore.rs`, and the
  cases of `tests/gitignore_matched_path_or_any_parents_tests.rs` and
  `tests/gitignore_skip_bom.rs` (copy their two `.gitignore` data files into
  `testdata/ignore/` under names that git does not interpret).

### P8.2 `[x]` Overrides and file types
- Depends on: P8.1
- Rust: `ripgrep/crates/ignore/src/overrides.rs`, `types.rs`, `default_types.rs`
- Lean: `Leangrep/Ignore/Overrides.lean`, `Leangrep/Ignore/Types.lean`,
  `Leangrep/Ignore/DefaultTypes.lean` (the 219 definitions).
- Done when: `lake test -- ignore-types` passes with 0 failed with the 9 tests of
  `overrides.rs`, the 19 `matched!` cases and `test_invalid_defs` of `types.rs`, a check that
  the table has 219 entries, and 10 spot checks of type globs.

### P8.3 `[x]` The directory ignore matcher
- Depends on: P8.2
- Rust: `ripgrep/crates/ignore/src/dir.rs`
- Lean: `Leangrep/Ignore/Dir.lean` (pure: `add_child` reads the directory's ignore files
  through the `FileSystem m` class of `Ignore/Api.lean`, D-005; `matched` applies rg's
  precedence), `Leangrep/Ignore/IO/Dir.lean` (the `FileSystem IO` instance).
- Done when: `lake test -- ignore-dir` passes with 0 failed with these `dir.rs` tests ported
  over temporary directories: `explicit_ignore`, `git_exclude`, `gitignore`,
  `gitignore_with_jj`, `gitignore_no_git`, `gitignore_allowed_no_git`, `ignore`,
  `custom_ignore`, `custom_ignore_over_ignore`, `custom_ignore_precedence`,
  `ignore_over_gitignore`, `exclude_lowest`, `errored`, `errored_both`, `errored_partial`,
  `errored_partial_and_ignore`, `not_present_empty`, `stops_at_git_dir`.

### P8.4 `[x]` Parent directories and global ignore files
- Depends on: P8.3
- `add_parents` and the absolute-base logic, repository detection (`.git` directory or file,
  linked worktrees, `.jj`), the global gitignore (`core.excludesFile` from the git config
  files, with rg's fallback), explicit ignore files.
- Done when: `lake test -- ignore-dir` passes with 0 failed with `absolute_parent`,
  `absolute_parent_anchored`, `multi_root_gitignore_order_independent`,
  `multi_root_custom_ignore_order_independent`, `git_info_exclude_in_linked_worktree` of
  `dir.rs` and `parse_excludes_file1` to `parse_excludes_file5` of `gitignore.rs`.
  (`absolute_parent_matchers_are_cached_across_roots` tests a cache; port it only if the cache
  is ported.)

### P8.5 `[x]` Walker
- Depends on: P8.4
- Rust: `walkdir-2.5.0/src/lib.rs`, `dent.rs`; `ripgrep/crates/ignore/src/walk.rs` (serial
  half)
- Lean: `Leangrep/Walkdir.lean` (depth-first, directory order as returned by the OS, depth
  limits, no symlink following), `Leangrep/Ignore/IO/Walk.lean` (the builder's core options,
  `DirEntry`, the serial iterator with the ignore stack, roots that are files, `-` for
  stdin). Define `Ignore.api` and `Ignore.IO.api`.
- Done when: `lake test -- walk` passes with 0 failed with these `walk.rs` tests ported:
  `no_ignores`, `custom_ignore`, `custom_ignore_exclusive_use`, `gitignore`,
  `explicit_ignore`, `explicit_ignore_exclusive_use`, `gitignore_parent`, `max_depth`,
  `min_depth`, `filter`, `empty`. Left for Phase 11: `max_filesize`, `symlinks`,
  `first_path_not_symlink`, `symlink_loop`. Never: `same_file_system`.
- Note (session 52): walkdir's link following, loop check, sorting, `max_filesize` and
  `skip_stdout` were small enough to port with the walker, so the four Phase 11 tests (and
  `from_iter`) already pass in suite `walk`. P11.9 is left with the CLI flags (P11.9a since
  session 102, which also gave walkdir's own tests a task, P11.9b).
- Note (session 73, P10R.8): that early port had no proposal; it is accepted under A-10
  (DECISIONS.md), which also moves `skip_stdout` to the core tier.

---

## Phase 9: CLI

### P9.1 `[x]` Argument lexer
- Depends on: P1.2
- Rust: `lexopt-0.3.2/src/lib.rs`
- Lean: `Leangrep/Lexopt.lean`.
- Done when: `lake test -- lexopt` passes with 0 failed with the UTF-8 cases of `test_basic`,
  `test_combined`, `test_long`, `test_dash_args`, `test_missing_value`, `test_weird_args`,
  `short_opt_equals_sign`, `multi_values` ported (at least 40 checks).

### P9.2 `[x]` Flag framework and the first flags
- Depends on: P9.1
- Rust: `ripgrep/crates/core/flags/mod.rs`, `parse.rs`, `lowargs.rs`, `defs.rs`
- Lean: `Leangrep/Core/Flags.lean`, `Core/Flags/Parse.lean`, `Core/Flags/LowArgs.lean`,
  `Core/Flags/Defs.lean` with `-e -i -s -S -F -w -x -v -n -N`.
- Done when: `lake test -- flags` passes with 0 failed with the `defs.rs` tests for those
  flags ported (`test_regexp`, `test_ignore_case`, `test_case_sensitive`, `test_smart_case`,
  `test_fixed_strings`, `test_word_regexp`, `test_line_regexp`, `test_invert_match`,
  `test_line_number`, `test_no_line_number`).

### P9.3 `[x]` The remaining core flags
- Depends on: P9.2
- Every other core-tier flag of SCOPE.md. Every later-tier and skip-tier flag is recognised and
  rejected with "flag is not supported" (exit code 2), not "unrecognized flag".
- Done when: `lake test -- flags` passes with 0 failed with the `defs.rs` test of every core
  flag ported (about 40 tests), and a check that all 104 flag names are known to the parser.

### P9.4 `[x]` HiArgs
- Depends on: P9.3, P8.5, P6.4
- Rust: `ripgrep/crates/core/flags/hiargs.rs`, `ripgrep/crates/cli/src/lib.rs`, `wtr.rs`
- Lean: `Leangrep/Core/Flags/HiArgs.lean`, `Leangrep/Cli.lean` (stdin and terminal
  detection, D-014), `Leangrep/Cli/Wtr.lean`. Paths (explicit, implicit `./`, stdin), the
  derived defaults, and the builders for matcher, searcher, printers and walker.
- Done when: `lake test -- flags` passes with 0 failed and at least 25 checks of derived values
  for combinations of arguments, path count and terminal state, each traceable to a rule in
  `hiargs.rs` (named in a comment).
- Note (session 75, P10R.10): those checks are suite `flags-hiargs` (`Tests/Main.lean`),
  which runs under the prefix `flags`.

### P9.5 `[x]` Main: search and `--files`. First usable version
- Depends on: P9.4
- Rust: `ripgrep/crates/core/main.rs`, `search.rs`, `haystack.rs`, `messages.rs`
- Lean: `Leangrep/Core/Main.lean`, `Core/Search.lean`, `Core/Haystack.lean`,
  `Core/Messages.lean`; `Main.lean` calls it. Remove the P6.5 slice.
- Done when: `scripts/difftest.sh testdata/diff/core-*.sh testdata/diff/slice.sh
  testdata/diff/rgtest-misc.sh` prints `0 failed`.

### P9.6 `[x]` Help and version
- Depends on: P9.5
- Rust: `ripgrep/crates/core/flags/doc/help.rs`, `doc/version.rs`
- Lean: `Leangrep/Core/Flags/Doc/Help.lean`, `Doc/Version.lean`. Own text (D-015): usage
  plus one line per supported flag, generated from the flag table.
- Done when: `lake test -- flags` passes with 0 failed with checks that the help text names
  every core flag and no unsupported one, and that `-h`, `--help`, `-V`, `--version` exit 0
  and write only to stdout.

---

## Phase 10: ripgrep's integration tests

Method in TESTING.md. Each task ports one batch of `rgtest!` cases to
`testdata/diff/rgtest-<file>.sh` and fixes what they reveal. Only cases whose flags are core
tier; the others are ported with their Phase 11 feature. Every case not ported gets a row in
TESTING.md's status table with the reason.

"Done when" for each: `scripts/difftest.sh testdata/diff/rgtest-<file>.sh` prints `0 failed`,
and TESTING.md's table accounts for every `rgtest!` in the batch.

- **P10.1 `[x]`** `tests/misc.rs`, first 48 of 95. Depends on: P9.5.
- **P10.2 `[x]`** `tests/misc.rs`, remaining 47. Depends on: P10.1.
- **P10.3 `[x]`** `tests/feature.rs`, all 82 (many need later-tier flags). Depends on: P9.5.
- **P10.4 `[x]`** `tests/regression.rs`, first 55 of 110. Depends on: P9.5.
- **P10.5 `[x]`** `tests/regression.rs`, remaining 55. Depends on: P10.4.
- **P10.6 `[x]`** `tests/binary.rs`, all 29. Depends on: P9.5.

---

## Phase 10R: fixes from the review

Session 65 reviewed phases 1 to 10 as a whole: against CLAUDE.md and DECISIONS.md
(standards), against every "done when" line and SCOPE.md (spec), and against real rg with
about 40,000 random and hand-written differential runs. The user asked for every finding to
be fixed or recorded before Phase 11 (DECISIONS.md A-10). The findings, with their
reproductions, are in the tasks below; the review's scratch files are not kept, so reproduce
from the commands given. "the difftest env" means the way `scripts/difftest.sh` runs a case:
same directory, `env -i HOME=<empty dir> PATH=/usr/bin:/bin`, both binaries with
`-j1 --no-mmap` first, stdin from `/dev/null`, stdout to a file.

Order: the harness first (later tasks add cases to it), then the four bugs a user can see,
then the records, the spec gaps, and the standards. Each task also requires, besides the
global conditions: no difftest case outside `later.sh` fails.

### P10R.1 `[x]` Difftest harness: no pass without a run; new run modes
- Depends on: P10.6
- Gap: `scripts/difftest.sh:82-88` (`run_one`). If `cd "$dir/${cwd:-}"` or the `<"$stdin"`
  redirect fails, neither binary runs, both exit codes are 1, and `compare` reads the
  previous case's stdout files, so the case passes. No current case triggers it.
- Fix: a failed setup is a harness error (exit 2, naming the case file and line); remove the
  previous case's output files before each run.
- Add the run modes P10R.4 and P10R.6 need, documented in the script header and TESTING.md
  section 4:
  - `t_full ARGS...`: stdout to `/dev/full`; compare the exit code and stderr presence.
  - `t_head N ARGS...`: stdout through `head -n N`; compare head's output, the binary's exit
    code (`PIPESTATUS`) and stderr presence.
  - `t_closed ARGS...`: stdin closed (`<&-`) instead of `/dev/null`.
- Done when: a throwaway case file with `t_in missing-dir foo`, and another with
  `t_stdin missing-file foo`, each make `scripts/difftest.sh` exit 2 (run them, do not commit
  them); `scripts/difftest.sh` on the existing files still prints `331 passed, 6 failed`,
  the 6 in `later.sh`; each new mode has one passing case in `testdata/diff/core-edge.sh`.
- Note (session 66): with the three new cases the whole run prints `334 passed, 6 failed`.
  The cases that still differ from rg under these modes (`t_full needle a.txt`, `t_full -h`,
  `t_head 1` on a big file, `t_closed needle`, `t_closed needle -`) were run by hand and fail
  for the reasons P10R.4 and P10R.6 give; those tasks add them.

### P10R.2 `[x]` Dangling symlinks when stdout is a file
- Depends on: P10R.1
- Bug: with stdout a regular file, a dangling or self-referential symlink anywhere in the
  searched tree makes the search fail. Repro in the difftest env:
  `printf 'needle\n' >a.txt; ln -s nonexistent broken; BIN needle >out`: rg exits 0 with
  stderr empty; leangrep exits 2 with `rg: ./broken: no such file or directory` (stdout is
  the same). With stdout a pipe, or with `--files`, both agree.
- Cause: `pathEquals` (`Leangrep/Ignore/IO/Walk.lean:117-121`, called at `:142`) runs
  `realPath` on every entry and turns its failure into an error. Rust
  (`ignore/src/walk.rs:2046-2065`) returns `Ok(false)` when the inodes differ, so it never
  resolves the link. Lean has no inodes (D-014): treat a failed `realPath` as "not stdout",
  since a path that does not resolve cannot be stdout. Update the header note at
  `Walk.lean:18-20`, which records only the cost.
- Scope: `skip_stdout` is one of the later-tier walker options P8.5 ported early (P8.5 note),
  and it is live through `Leangrep/Core/Flags/HiArgs.lean:449`. SCOPE.md now lists it as core
  (A-10).
- Done when: `testdata/diff/core-walk.sh` has a scratch tree with a dangling and a
  self-referential symlink, searched with no path, with `./`, with the link named
  explicitly, and with `--files`, all passing; `lake test -- walk` passes with 0 failed and a
  new check that `pathEquals` on a dangling link is `false`.
- Note (session 67): the six cases are at the end of `core-walk.sh` (a dangling link at the
  top and in `sub/`, a link to itself); without the fix the no-path and `./` cases fail.
  `walk` also checks a self-loop and a link to the stdout file itself.

### P10R.3 `[x]` Line buffer kept between searches; stdin reads
- Depends on: P10R.1
- Bug A: Rust keeps one `LineBuffer` per `Searcher` (`searcher/mod.rs:619,760`), and
  `clear()` keeps the grown allocation (`line_buffer.rs:335`). After a line over 64 KiB, later
  files are read in bigger chunks, so binary detection sees more bytes per fill. The port
  builds a fresh buffer per search (`Leangrep/Searcher.lean:111`). Repro: `l` = 70000 × `x` +
  `\n`; `b` = `needle\n` + 40000 × `y\n` + `\0\n`; `needle l b`: rg prints
  `b: binary file matches (found "\0" byte around offset 80007)`, leangrep prints `b:needle`
  and so on. Searching a directory that holds such files, rg prints nothing for `b` and
  leangrep prints its matches and the `WARNING: stopped searching binary file` line.
- Fix: keep the line buffer across searches as Rust does. If that changes `Searcher`'s
  `Api.lean`, write the proposal in DECISIONS.md part 3 first (rule 4). Correct the records
  that call this a performance matter only: PROGRESS.md "Per-search allocation and line
  copies" and `Leangrep/Searcher/Searcher.lean:17`.
- Bug B: stdin. `s4` = 4000 × `y\n` + `needle\n` + 150 × `y\n` + `\0\n`; `needle < s4`: rg
  prints `needle`, then `binary file matches (found "\0" byte around offset 8307)`; leangrep
  prints only the message. With the NUL at offset 8087 they agree, so rg's first fill from
  stdin seems to end at 8192 bytes (unverified; perhaps the 8 KiB `BufReader` of Rust's
  `Stdin`). Find the cause and match it in `Leangrep/Searcher/IO.lean:22`.
- Done when: `testdata/diff/core-binary.sh` has the two-file case in both orders, the
  directory case, the `s4` case through `t_stdin`, and the offset-8087 variant, all passing;
  `lake test -- searcher` passes with 0 failed.
- Note (session 68): `Api.lean` is unchanged. `searchReaderWith` takes the line buffer and
  returns it, `searchReader` is that on a new buffer, and `Core.SearchWorker` keeps the
  buffer between searches (D-005, "Line buffer"). Bug B is the 8 KiB `BufReader` of Rust's
  `Stdin`, confirmed: the searcher's 3-byte BOM read fills it, and the next read gets the
  8189 bytes left. `Searcher.Stdin` ports it, with the buffer process-wide as in Rust. Open:
  a search that fails keeps the buffer from before it (`ponytail:` in `Glue.lean`).

### P10R.4 `[x]` Write errors on stdout
- Depends on: P10R.1
- Bug: `main.rs:43-65` (exit 0 on a broken pipe, otherwise print the error and exit 2) is
  not ported. `Leangrep/Core/Main.lean:14-15` says Lean "reports no error kind to tell a broken
  pipe apart", but the uncaught exception names it. Observed:
  - `BIN line big.txt | head -1`: leangrep writes
    `uncaught exception: resource vanished (error code: 32, broken pipe)` to stderr; rg writes
    nothing.
  - `BIN foo a.txt >/dev/full`: rg exits 0, leangrep 1. `BIN -h >/dev/full`: rg 2,
    leangrep 1.
- Fix: catch IO errors at the top as `main.rs` does; recognise a broken pipe from the
  `IO.Error` value (check which constructor and errno Lean v4.35.0 gives for `EPIPE`). Find
  in the Rust why a search into `/dev/full` exits 0 and match it. Correct the header claim.
  SCOPE.md now lists "Graceful exit on a closed pipe" as core (A-10).
- Done when: `testdata/diff/core-edge.sh` has `t_head 1` and `t_full` cases for a search
  with many matching lines, `--files`, `-c`, `-l`, `--help` and `--version`, all passing.
- Note (session 69): `--help` and `--version` are cut with `t_head 0`, not `t_head 1`: their
  first line is our own text (D-015), so `t_head 1` can never match; at 0 lines only the
  exit code and stderr are compared, and the case still fails on the old binary. The cause
  of the `/dev/full` exit 0 is Rust's 8 KiB `BufWriter`: output that fits is written when it
  is dropped, which ignores errors. `Cli.StandardStream` ports it.

### P10R.5 `[x]` Size limit during repetition compilation
- Depends on: P10R.1
- Bug: `-e 'a{4294967295}'`: rg exits 2 in 0.06 s with "compiled regex exceeds size limit";
  leangrep was still running when killed after 20 s. `Leangrep/RegexAutomata/Nfa/Thompson/Compiler.lean:399`
  builds `Array.range n` before compiling; Rust's `c_exactly` takes a lazy iterator, and the
  size-limit error stops it after a few thousand copies. Check `c_at_least` and `c_bounded`
  for the same shape.
- Done when: `testdata/diff/core-edge.sh` has `a{4294967295}` and one large-count case each
  for `{n,}` and `{n,m}`, all passing in under 1 s each; `lake test -- automata-nfa` passes
  with 0 failed (3 skipped, A-9) and a new check that compiling `a{4294967295}` returns the
  size-limit error.
- Note (session 70): only `c_exactly` had the shape; `c_at_least` and `c_bounded` reach it
  through their `c_exactly` prefix, and `c_bounded`'s own loop was already a lazy range
  (`a{1,4294967295}` took 0.4 s before the fix too). `cConcat` now takes a length and an index
  function. The cases take about 0.45 s each in `leangrep` (rg: 0.06 s), the time to make the
  3.3 million states the 100 MiB limit allows.

### P10R.6 `[x]` Closed stdin
- Depends on: P10R.1
- Bug: `BIN foo <&-`: rg searches `./` and exits 0; leangrep exits 2 with
  `rg: <stdin>: invalid argument`. Probably the stdin heuristic of D-014 in
  `Leangrep/Cli.lean` takes a closed descriptor 0 for a readable one.
- Fix: a closed stdin is not readable. If Lean cannot tell, record why in D-014 and leave it
  to P10R.7's divergence table.
- Done when: a `t_closed` case in `testdata/diff/core-edge.sh` (a search with no path, and
  with `-`) passes, or the divergence is recorded in D-014 with the reason.
- Note (session 71): fixed, so P10R.7 item 5 has nothing to record. The cause is not the
  D-014 heuristic itself: Rust's runtime opens `/dev/null` on a standard descriptor that is
  closed at startup (`sanitize_standard_fds`), and Lean's runtime instead takes descriptor 0
  for libuv's epoll handle, which the heuristic took for a pipe. `Cli.sanitizeStandardFds`
  ports it for all three descriptors (D-014, "Closed standard descriptors"). Six cases in
  `core-edge.sh`; closed stdout and stderr were checked by hand only (the harness has no
  mode for them).

### P10R.7 `[x]` Record the known divergences
- Depends on: P10R.6
- Write each as a row of TESTING.md "Known divergences" (which says "Empty so far") with a
  command that shows it, and the decision it rests on:
  1. **Match bounds of `meta`.** rg's `ReverseSuffix` strategy
     (`regex-automata-0.4.15/src/meta/strategy.rs:1335-1356`) returns the first occurrence of
     the pattern's suffix literal that matches in reverse, with no fallback to the core
     engine, so it can report a later, shorter match than leftmost-first. Lines selected
     are the same; spans differ (`-o`, `--column`; later `-r`, `--json`,
     `--count-matches`). Repro: `printf 'bar..\n' >f`; `-o -e '(?:\w+\.)?\.' f`: rg prints
     `.` twice, leangrep `bar..`; with `--column`, rg `1:4:bar..`, leangrep `1:1:bar..`.
     Also `-o -e '(?:δ(?-u:\w)|(AA)??)_'` on `δ__`. Write it as D-022, correct D-006's
     reason ("every `meta` strategy returns identical results"), PLAN.md's engine table
     ("result-equivalent to `meta::Regex`") and the header of
     `Leangrep/RegexAutomata/Meta/Strategy.lean:10-11`, and add to Phase 12 that matching
     it needs `ReverseSuffix` (literal extraction and P11.16's reverse NFA).
  2. **Size limit through the reverse NFA.** `-e '\pL{2600}'` (up to about 5600): rg exits 2
     with "compiled regex exceeds size limit of 104857600", leangrep exits 1. The forward
     limits agree (both fail between 5600 and 5800). Same cause as the inverted doc check
     in `Tests/AutomataMeta.lean:65-73` (P3.11 note); D-006.
  3. **`--mmap`.** Of the 8 `mmap_*` cases of `tests/binary.rs`, 5 differ from rg
     (`mmap_match_near_nul`, `mmap_match_count` and `mmap_text_flag` agree). Example:
     `--mmap -n 'Project Gutenberg EBook' hay`, where leangrep adds `binary file matches
     (found "\0" byte around offset 77041)`. D-009.
  4. **Capture names with letters newer than Unicode 16.** `-o -e '(?P<꟎>hello)'` (U+A7CE):
     rg prints `hello`, leangrep exits 2 ("invalid capture group character").
     `Leangrep/RegexSyntax/Ast/Parse.lean:56` uses regex-syntax's Unicode 16 `Alphabetic`
     table for Rust's `char::is_alphabetic`, and the rg binary's std is newer. Recorded in
     the module header and PROGRESS.md; add a decision.
  5. **Closed stdin**, if P10R.6 could not fix it.
- Done when: the rows exist and each command, run in the difftest env, shows the difference
  stated; D-022 exists; `grep -rnE 'result-equivalent|identical results' PLAN.md
  DECISIONS.md Leangrep` finds only corrected text.
- Note (session 72): five rows (item 1 has two, `-o` and `--column`; item 5 has none, P10R.6
  fixed it). The grep now finds only this task's own text, which quotes the two phrases; the
  corrected places say "leftmost-first" and "the same results". Item 2's range is exact:
  rg fails from `\pL{2448}`, both from `\pL{5664}`. Item 4's decision is D-023. Also
  corrected: D-013's list and D-009 (the `--mmap` consequence). A Rust program against the
  reference crate confirmed that items 1 and 2 come from the lazy DFA's strategies and its
  reverse NFA (D-022, D-006).

### P10R.8 `[x]` Spec gaps: amended lines, weak tests, stale records
- Depends on: P10R.7
- Done-when lines changed in practice without a proposal (rule 4). Amend them under A-10,
  each with a note naming A-10:
  - P5.7 permits 3 named skips, but `searcher-glue` skips 287: the other 284 are the
    `multiline-*` configurations of `testutil.rs` (142 × the reader and slice strategies).
    Name them in P5.7, and make P11.6's line require `searcher-glue` with 0 skipped.
  - P7.2 asks for "every record of `glob.jsonl` (at least 3,000)"; the file has 876 records
    and the session counted 118,461 (glob, options, path) checks instead. Restate the floor
    in checks.
- Weak tests:
  - `Tests/SyntaxTypes.lean:175` compares `api.isMetaCharacter c` with `isMetaCharacter c`,
    the same function: nine checks that cannot fail. Compare with literal expected values.
  - `Tests/SyntaxGolden.lean:216` still has the P2.2 floor of 300; raise it to P2.4's 1,200.
  - `hir/print.rs`'s `roundtrip` re-parses each printed HIR. `Tests/SyntaxHirBuild.lean:12`
    says that is "left to the golden data (P2.11)", but no suite re-parses, and 30 of its 70
    patterns (for example `[a-z--b-c--x-y]`, `(?U)a{1,5}`) are not in `syntax.jsonl`. Port
    the round trip literally (parse, translate, print, parse and translate again, compare)
    and correct the comment.
  - `buildGlobal`: PROGRESS.md session 51 says "Phase 9 difftests will exercise it"; only
    `rgtest-regression.sh:548` (`GIT_CONFIG_GLOBAL`) does. Add checks for
    `~/.gitconfig`'s `core.excludesFile`, `$XDG_CONFIG_HOME/git/ignore` and the default
    `$HOME/.config/git/ignore`.
  - `glue.rs`'s `scratch` test (no assertions) is neither ported nor mentioned: mention it.
- Stale or missing records:
  - PROGRESS.md session 43 counts `max_columns_with_count*` as 3 tests; there are 4.
  - Later-tier paths ported without a behavioural test, unreachable from the CLI: `-M`,
    `--trim`, `-b` and per-match output in `Leangrep/Printer/Standard.lean:152,156,256,284`;
    `stopOnNonmatch` in `Leangrep/Searcher/Core.lean:71,284,330`. Say so in the module
    headers, and make sure P11.4 and P11.5 name the tests that will cover them.
  - The early port of later-tier walker options in P8.5 (link following, loop check,
    sorting, `max_filesize`, `skip_stdout`): record it under A-10.
- Done when: `lake test` passes with 0 failed, skips unchanged; `syntax-types` has no check
  comparing a function with itself; `syntax-hir-build` round-trips all 70 patterns of
  `roundtrip`; `ignore-dir` (or a difftest with `t_env`) has at least 3 new `buildGlobal`
  checks, passing; the amended lines carry their A-10 note.
- Note (session 73): `roundtrip` has 71 calls on 70 patterns (`\xff` twice, once through
  `roundtrip_bytes`); each is now three checks. The `buildGlobal` checks are 7 `t_env` cases
  at the end of `testdata/diff/core-walk.sh`, so rg is the judge. P7.2's floor is 100,000
  checks (the suite makes 118,461) and `Tests/Glob.lean` enforces it. `syntax-types`'s
  `api.parse` check compared `api.parse` with `parse`; it now compares with the expected
  HIR too. The whole difftest run prints `386 passed, 6 failed`, the 6 in `later.sh`.

### P10R.9 `[x]` Standards A: breaches of documented rules
- Depends on: P10R.8
- Rule 3: `Leangrep/Core/Flags/Defs.lean:61` to `:1051` has 60 placeholder bodies
  (`update _ args := .ok args -- Phase 11 ports the update with the flag`) without `STUB`.
  Mark each with `STUB` and the Phase 11 task that replaces it; one PROGRESS.md "Stubs" row
  per task.
- Rule 9: PORT_MAP.md allows four statuses. Rows with `partial` (lines 126, 127, 200, 282,
  283, 284, 292) and `done (regex path)` (231, 232) get an allowed status, with the detail in
  Notes.
- Rule 5: `Leangrep/RegexAutomata/Nfa/Thompson/PikeVM.lean` (helpers and
  `epsilonClosureExplore` before `isMatch`) and `Leangrep/Printer/Standard.lean`
  (`StandardImpl` helpers before `sink`, `StandardSink` methods last) are reordered from the
  Rust with no note. Log the reason in each header and in PROGRESS.md, as
  `Compiler.lean:29`, `Searcher/Core.lean:12` and `Ast/Parse.lean:20` do.
- Header: `Leangrep/Globset/Glob.lean:18` says `GlobMatcher` and `compile_matcher` are not
  ported yet; they are, at `:298` and `:304`.
- D-021: Lean keywords take guillemets: `FlagLookup.match_` (`Core/Flags/Parse.lean:72`) and
  `type_` (`Core/Flags/Defs.lean:972`). `Leangrep/RegexSyntax/Hir/Translate.lean:80-85`
  uses primes (`caseInsensitive'` and five more) for names that clash; use D-021's `?`
  suffix if it is the same kind of clash, otherwise extend D-021 to cover it.
- Done when: `scripts/lint.sh` prints `lint: ok` and lists the new `STUB` markers, each with
  a Stubs row; `grep -nE '\| (partial|done \()' PORT_MAP.md` prints nothing; `lake test`
  passes with 0 failed, counts unchanged.
- Note (session 74): of the 60 bodies, 47 belong to later-tier flags and are `STUB`s (ten
  Stubs rows, P11.2 to P11.5 and P11.7 to P11.12; session 102 split P11.9 and P11.11 into a
  and b, and the rows name the new ids). The other 13 belong to skip-tier flags,
  which no task ports: they are not stubs, and their comment now says "skip tier" instead of
  promising Phase 11. The seven `partial` rows are `in progress` with their open Phase 11
  tasks added to the Task column, as the searcher's rows already were; the two globset rows
  are `done`. `type` is not a Lean keyword in v4.35.0, so `type_` became plain `type`;
  `match_` became `«match»`. The six primed getters of `Translate.lean` take `?`: three
  getters elsewhere already did for a clash with a field, and D-021 now says "constructor or
  field".

### P10R.10 `[x]` Standards B: markers, imports, suite names, smells
- Depends on: P10R.9
- `-- ponytail:` markers (rule 6) for shortcuts recorded only in PROGRESS.md "Performance
  notes": `PikeVM.lean:115-123` (slot copies), `Leangrep/RegexAutomata/Meta/Regex.lean:113-122`
  (a new cache per search), `Leangrep/Searcher/LineBuffer.lean:97,157` (copies). Check that
  every other Performance note has its marker too.
- `Leangrep.lean` must import every finished module. Add `Core.Flags`, `Core.Flags.Defs`,
  `Core.Flags.LowArgs`, `Core.Flags.Doc.Help`, `Core.Flags.Doc.Version`,
  `RegexSyntax.Hir.Interval`.
- Suite names: `searcher-util`, `searcher-mod` and `flags-hiargs` (`Tests/Main.lean`) are not
  names PLAN.md uses (they run under the prefixes `searcher` and `flags`). Name them in the
  notes of P5.2, P5.7 and P9.4.
- Code smells (judgement calls from the review; rule 5 wins where the Rust has the same
  shape, and then say so in PROGRESS.md):
  - Duplicated digit folds: decimal at `Ast/Parse.lean:404`, `Matcher/Interpolate.lean:35`,
    `Core/Flags/Defs.lean:34`; hex at `Ast/Parse.lean:630`, `UnicodeTables.lean:44`. One
    helper each, in a module all users already import.
  - `FindMatches.toArray` and `CapturesMatches.toArray` (`PikeVM.lean:440-459`), Lean-only
    twins: one helper.
  - The loop `for _ in [0:buf.size + 1] do let some (line, st) := stepper.nextMatch buf |
    break; stepper := st`, five times in `Leangrep/Searcher/Core.lean` (`:223`, `:235`,
    `:255`, `:264`, `:318`): one helper.
  - `PikeVM.lean:328`, `curr := { next with set := next.set }`, updates nothing: write what
    it means.
- Done when: `grep -c 'ponytail:'` finds a marker for each Performance note;
  `lake build` and `lake test` pass with 0 failed and unchanged counts; `scripts/lint.sh`
  prints `lint: ok`.
- Note (session 75): every Performance note now ends with "Marker:" and the place of its
  `ponytail:` comment; nine were added. The decimal fold has no project module that its
  three users all import, so the helper is the standard library's `String.toNat?`, behind
  each user's own all-digits check (alone it also reads `1_000`); the hex helper is
  `UnicodeTables.hex`. `Meta/Regex.lean` had the same `toArray` twins as `PikeVM.lean`: one
  `Util.Iter.collect` serves all four. The stepper loop is in Rust five times too, as
  `while let`; the helper (`LineStep.matches`, a `ForIn`) makes the Lean loop one line like
  the Rust one. Counts: `lake test` printed the same lines as the commit before, then two
  checks were added for the `1_0` case (`matcher` 67, `flags` 1454).

---

## Phase 14: reverse NFA

Planned in session 80 at the user's request (DECISIONS.md A-12, D-024), with Phases 15 and 16.
The three stand before Phase 11 in this file because they run before its remaining tasks
(confirmed by the user, A-13).

`meta` compiles a reverse NFA next to the forward one whenever its configuration allows a DFA
(`regex-automata-0.4.15/src/meta/strategy.rs:493-520`), with `shrink(false)` (`:466`). So the
non-shrinking reverse path is the one rg runs, and the one ported here. The shrinking path
(`nfa/thompson/range_trie.rs`, reached only with `shrink(true)`) stays skipped (D-024).

### P14.1 `[x]` Reverse Thompson compiler (was P11.16, before that P3.6b; A-9, A-12)
- Depends on: P3.8
- Rust, all under `regex-automata-0.4.15/src/nfa/thompson/`: in `compiler.rs` the `reverse`
  option (`:199`, `:475`, `:528`) and every place that reads it: `compile` (`:960-1013`: the
  `UnsupportedCaptures` error, `set_reverse`, and `all_anchored` taken from
  `look_set_suffix` and `Look::End`), `c_concat` (`:1041-1061`), `c_alt_slice` (`:1082-1086`),
  `c_unicode_class` (`:1416-1423`), `c_unicode_class_reverse_with_suffix` (`:1531-1565`),
  `add_look` (`:1670-1675`). `map.rs:190-296` (`Utf8SuffixMap`, `Utf8SuffixKey`).
  `literal_trie.rs:100-117` (`LiteralTrie::reverse`, `add` from the back). `error.rs:75`,
  `:127`, `:175` (`UnsupportedCaptures` and its message).
- Lean:
  - `Nfa/Thompson/Compiler.lean`: `Config.reverse` (an `Option Bool` like its other fields).
    No `shrink` field: the port always behaves as `shrink(false)`. `cConcat` already takes a
    length and an index function (P10R.5), so in reverse it counts the index from the end.
    `cUnicodeClassReverseWithSuffix`, with a suffix cache of capacity 1000 (`compiler.rs:747`)
    cleared for each class. `addLook` applies `Hir.Look.reversed`, which exists.
  - `Nfa/Thompson/Map.lean`: `Utf8SuffixMap` with Rust's hash (`map.rs:254-269`), next to
    `Utf8BoundedMap`.
  - `Nfa/Thompson/LiteralTrie.lean`: the `rev` flag and `LiteralTrie.reverse`.
  - `Nfa/Thompson/Error.lean`: the `UnsupportedCaptures` kind.
- Oracle: the `nfa` subcommand takes `reverse` as a corpus line's first field (captures
  `none`, `reverse(true)`, `shrink(false)`) and writes `"reverse": true` in the record.
  Reverse lines go at the end of `scripts/nfa-corpus.txt`.
- Done when: `lake test -- automata-nfa` passes with 0 failed and 0 skipped, with
  - `compile_non_binary_union`, `compile_yes_reverse_unanchored_prefix_with_start_anchor` and
    `compile_no_reverse_unanchored_prefix_with_end_anchor` ported with their exact state
    lists, in place of the skip in `reverseSkipped`;
  - at least 30 `reverse` corpus lines whose `NFA.toDebug` equals the golden record: classes
    that are not ASCII (`\pL`, `[α-ω]`, `\w`, `.`, `[^a]`), an ASCII class, a literal, a
    concatenation of three different pieces, an alternation of literals (the reverse trie),
    one line for each of the 18 look kinds, greedy and lazy repetitions, several patterns on
    one line, a pattern anchored at its end and one anchored at its start;
  - the scalar-by-scalar simulation of P3.8 (`utf8Automata`) run on the reverse NFAs of the
    same classes, fed each encoding back to front;
  - `reverse` with `WhichCaptures.all` and with `implicit` failing with Rust's message
    ("currently captures must be disabled when compiling a reverse NFA").

### P14.2 `[x]` `meta` builds the reverse NFA
- Depends on: P14.1
- Rust: `regex-automata-0.4.15/src/meta/strategy.rs:493-520` (`Core::new`).
- Lean: `Meta/Strategy.lean`: `Core` gets `nfarev : Option NFA`. It is `none` when the
  configuration has both `hybrid` and `dfa` off (the two fields exist in
  `RegexAutomata/Api.lean` and are on by default, as in rg); otherwise it is compiled from
  the same HIRs and Thompson configuration with captures `none` and `reverse := true`, and
  its build error is the regex's build error. No search uses it yet.
- Why now: it removes a known divergence. rg rejects `\pL{2448}` to `\pL{5663}` because this
  second NFA exceeds the size limit (D-006, TESTING.md "Known divergences").
- Caution: Rust builds no NFA at all when a pattern breaks down to a literal search
  (`strategy.rs:78-100`: the `Pre` strategy returns before `Core::new`). The port has no
  `Pre` and always builds `Core`, so a set of literals big enough to pass the size limit
  fails here and not in rg; with a second NFA that point comes sooner. Measure it (`-F` with
  a generated pattern list, growing until either binary fails) and record the result: under
  "Known divergences" if a size below the limit of either NFA separates the two.
- Done when:
  - `testdata/diff/core-edge.sh` has `-e '\pL{2447}' f` (exit 1 in both) and
    `-e '\pL{2448}' f` (exit 2 in both) and prints `0 failed`; the row is removed from
    TESTING.md "Known divergences" and D-006's second bullet says so;
  - `automata-meta`'s `nfa_size_limit` check is Rust's doc example as written
    (`meta/regex.rs:409-420`: `\pL` fails with a 20 KiB limit), and a second check keeps
    today's values under `hybrid := false, dfa := false` (fails at 16 KiB, builds at 20);
  - `lake test -- regex` still reports 0 failed for engine `meta`;
  - PROGRESS.md records the time of `-n the reference/ripgrep/crates` before and after (every
    regex is now compiled twice); if it grows by more than a tenth, add a performance note.

---

## Phase 15: byte classes, the sparse DFA search, determinization

What a DFA search needs when the DFA already exists, then the half of the determinizer that
needs no DFA to write into (DECISIONS.md D-024). The order serves P11.4b: reading and running
a serialised sparse DFA comes first (P15.1 to P15.4), because bstr's grapheme segmentation is
exactly that (P15.5). P11.4b is listed here, after P15.5, and keeps its id. Determinization
follows (P15.6 to P15.8).

How Rust divides the work, which these tasks follow:

- A sparse DFA is only ever made from a dense one (`sparse::DFA::from_dense`,
  `dfa/sparse.rs:226`) or read from bytes (`from_bytes`, `:985`). This phase ports the reader
  and the search; the conversion comes with the dense DFA (P16.4).
- The determinizer is two modules. `util/determinize/` holds what the lazy DFA and the dense
  DFA share: the representation of a state (a set of NFA states, its match patterns and its
  look-behind facts) and the transition function over such states. `dfa/determinize.rs` is
  the worklist that writes them into a dense table, so it cannot be ported before the table
  (P16.1).
- Serialised integers are little-endian here: Lean runs on little-endian Linux (D-014), and
  Rust reads native-endian. A big-endian file fails the endianness check, as it does in Rust
  on such a machine.

All Rust paths in this phase and the next are under `regex-automata-0.4.15/src/` unless they
name another crate. New Lean modules go under `Leangrep/RegexAutomata/Dfa/` and
`Leangrep/RegexAutomata/Util/`.

### P15.1 `[x]` Alphabet: units, byte classes, byte sets
- Depends on: P1.4
- Rust: `util/alphabet.rs`
- Lean: `Util/Alphabet.lean`: `Unit` (`u8`, `eoi`, `as_u8`, `as_eoi`, `as_usize`, `is_byte`,
  `is_eoi`, `is_word_byte`, `Debug`); `ByteClasses` (`empty`, `singletons`, `from_bytes`,
  `write_to`, `set`, `get`, `get_by_unit`, `eoi`, `alphabet_len`, `stride2`, `is_singleton`,
  `iter`, `representatives`, `elements`, `element_ranges`, `Debug`); `ByteClassSet` (`empty`,
  `set_range`, `add_set`, `byte_classes`); `ByteSet` (`empty`, `add`, `remove`, `contains`,
  `contains_range`, `iter`, `iter_ranges`, `is_empty`, `from_bytes`, `write_to`). Iterators
  are arrays, as elsewhere in the port. The two `from_bytes` need three readers of
  `util/wire.rs` (`check_slice_len`, `try_read_u128`, the error type): start `Util/Wire.lean`
  with them, P15.2 fills in the rest.
- Port as Rust has it: `ByteSet::from_bytes` (`alphabet.rs:808-822`) reads both 128-bit
  halves from the same offset, so a set read back has its high half equal to its low half
  (confirmed on the reference in session 80: a DFA with quit bytes `0x80..=0xFF` forgets them
  on a round trip). A check pins it.
- Done when: `lake test -- automata-alphabet` passes with 0 failed and at least 40 checks:
  the six tests of `alphabet.rs` ported (`byte_classes`, `full_byte_classes`,
  `elements_typical`, `elements_singletons`, `elements_empty`, `representatives`); `ByteSet`
  against a 256-entry `Array Bool` model on 500 generated add and remove sequences, with
  `iter_ranges` giving the maximal runs; `ByteClasses.fromBytes` of `write_to`'s output for
  20 generated class maps, and its error for a class not below the alphabet length; the
  `Debug` form of `ByteClasses` for the singleton map and for the map of `byte_classes`.

### P15.2 `[x]` Wire readers, special states, start configurations
- Depends on: P15.1
- Rust: `util/wire.rs` (reading half), `dfa/special.rs`, `util/start.rs`, `dfa/start.rs`,
  `Flags` in `dfa/dense.rs:4700-4747`
- Lean:
  - `Util/Wire.lean`: `DeserializeError` with every kind and its `Display` text;
    `read_label`, `read_endianness_check`, `read_version`, `try_read_u16`, `try_read_u32`,
    `try_read_u16_as_usize`, `try_read_u32_as_usize`, `read_u16`, `read_u32`,
    `read_pattern_id`, `read_pattern_id_unchecked`, `try_read_state_id`, `read_state_id`,
    `read_state_id_unchecked`, `mul`, `add`, `shl`, `padding_len`. Each reads at an offset of
    a `ByteArray` and returns the value with the count read, as Rust does. Not ported:
    alignment (`AlignAs`, `check_alignment`, `skip_initial_padding`, `alloc_aligned_buffer`,
    `u32s_to_*`), which a `ByteArray` does not have. The writers come with P16.4.
  - `Dfa/Special.lean`: `Special` with `from_bytes`, `validate`, `validate_state_len` and
    the six `is_*_state` predicates. Its builder half (`new`, `remap`, `set_max`,
    `set_no_special_start_states`, `write_to`) comes with P16.1 and P16.4.
  - `Util/Start.lean`: `Start`, `StartByteMap` (`new` from a `LookMatcher`, `get`,
    `from_bytes`), `Config` (`from_input_forward`, `from_input_reverse`).
  - `Dfa/Start.lean`: `StartKind` (`from_bytes`, `has_unanchored`, `has_anchored`).
  - `Dfa/Dense.lean`, started here with `Flags` only (`from_bytes`), because Rust defines it
    there and the sparse DFA uses it.
- Done when: `lake test -- automata-dfa` passes with 0 failed and at least 45 checks: the
  four tests of `util/start.rs` (`start_fwd_done_range`, `start_rev_done_range`, `start_fwd`,
  `start_rev`) and `padding` of `wire.rs` ported; every reader on a buffer it accepts and on
  one a byte too short (the error's text is Rust's); `read_label` with another label and with
  no NUL in 256 bytes; `read_endianness_check` on `FF FE 00 00` and on `00 00 FE FF` (Rust:
  "endianness mismatch: expected 0xFEFF but got 0xFFFE0000. (Are you trying to load an object
  serialized with a different endianness?)"); `read_version` on another version;
  `Special.fromBytes` on a valid layout and one check per `err!` branch of `validate`;
  `StartByteMap.new` for the default terminator and for terminator `a` (the
  `CustomLineTerminator` entry); `StartKind` and `Flags` for each value.

### P15.3 `[x]` Sparse DFA: reading
- Depends on: P15.2
- Rust: `dfa/sparse.rs`: `DFA` (`:112`), `from_bytes` and `from_bytes_unchecked` (`:985`,
  `:1037`), `Transitions` (`:1259`: `from_bytes_unchecked`, `validate`, `state`, `try_state`,
  `states`), `StartTable` (`:1776`: `from_bytes_unchecked`, `validate`, `start`, `iter`),
  `State` (`:2261`: `next`, `next_eoi`, `range`, `next_at`, `pattern_id`, `pattern_len`,
  `accelerator`, `write_to_len`), `Seen`, the three `Debug` impls, and the methods of the
  `Automaton` impl that are not searches (`:1119-1247`).
- Lean: `Dfa/Sparse.lean`. A state ID is the byte offset of the state in the transition
  bytes. `State` holds offsets into that one `ByteArray` (no copy per transition). The DFA
  has no prefilter field (a deserialised DFA never has one, `:1071`). `toDebug` is Rust's
  `Debug`, with `fmt_state_indicator` of `dfa/automaton.rs:2207`.
- Test data (D-003): a new `scripts/gen-dfa-testdata.sh` copies from
  `reference/bstr-1.13.0/src/unicode/fsm/` into `testdata/dfa/`:
  `grapheme_break_fwd.littleendian.dfa`, `grapheme_break_fwd.bigendian.dfa`,
  `grapheme_break_rev.littleendian.dfa`, `simple_word_fwd.littleendian.dfa` (and, for P16.4,
  the three dense files named there). Add the script to CLAUDE.md's command table and
  `testdata/dfa/` to its layout; credit bstr in README.md.
- Oracle: `tools/oracle` enables regex-automata's `dfa-search` feature (no new crate) and
  gets a `sparse-dfa` subcommand: for each file name on stdin, `nread`, the `Debug` form's
  length and FNV-1a hash, state length, pattern length, the start kind, the alphabet length,
  the three flags and both universal start states. Golden file
  `testdata/golden/sparse-dfa.jsonl`.
- Known about `grapheme_break_fwd.littleendian.dfa` (session 80, read by the reference):
  22,420 bytes, all read; 546 states of which 73 match and none is accelerated; one pattern;
  anchored starts only; alphabet length 106; flags `has_empty: false, is_utf8: true,
  is_always_start_anchored: false`. Its universal anchored start field holds 9600 while its
  start table says 5441: the file was written by an older regex-automata, `from_bytes` does
  not validate the field, and no search without a prefilter reads it. Keep the value as read.
- Done when: `lake test -- automata-dfa` passes with 0 failed and
  - each of the three little-endian files reads with `nread` equal to its length and agrees
    with its golden record in every field, the `Debug` hash included;
  - the big-endian file fails with the endianness error;
  - every one of 200 prefixes of the grapheme file (lengths spread over the whole file,
    among them 0, 31, 47 and the length less one) fails with an error and no panic;
  - at least 12 corruptions of the grapheme file give what Rust gives, the error's text or
    success (each an offset and the bytes written there, listed in the oracle's corpus and
    answered in its record), among them the label, the version, a state's transition count
    set to 0 and to 258, an accelerator length of 4, a start ID that is no state, and a
    start ID moved to a match state.

### P15.4 `[x]` The `Automaton` class and the DFA search
- Depends on: P15.3
- Rust: `dfa/automaton.rs` (the trait `:108`, `start_state_forward` and
  `start_state_reverse` `:281-330`, `try_search_fwd` `:1297`, `try_search_rev` `:1486`,
  `StartError` `:2092`), `dfa/search.rs` (`find_fwd`, `find_rev`, `init_fwd`, `init_rev`,
  `eoi_fwd`, `eoi_rev`), `dfa/accel.rs:93-127` (`find_fwd`, `find_rev`), `util/empty.rs:175`
  (`skip_splits_rev`)
- Lean: `Dfa/Automaton.lean`: `class Automaton A` with the required methods and the
  provided ones as functions after the class (as `Matcher.lean` does); `Dfa/Search.lean`;
  `Dfa/Accel.lean` with the two searches over `Leangrep/Memchr.lean`; `skipSplitsRev` in
  `Util/Empty.lean`; the `Automaton` instance of `Sparse.DFA`.
  - Already there from P15.3: `StartError` and `fmtStateIndicator` in `Dfa/Automaton.lean`
    (the latter over a structure of predicates: make it take the class), and the sparse
    DFA's non-search methods as plain functions (the instance wraps them).
  - The four-fold unrolled loop of `find_fwd_imp` and `find_rev_imp` is one step per
    iteration here: same states visited, same result (mark it in the module header).
  - No prefilter: the `pre` branches of `find_fwd` are left out, and `get_prefilter` with
    them, until Phase 12.
  - Not ported: the overlapping searches (`try_search_overlapping_*`,
    `try_which_overlapping_matches`, `OverlappingState`), as for the PikeVM (P3.10).
- Oracle: a `dfa-search` subcommand. Each corpus line names a file of `testdata/dfa/`, the
  direction, anchored or not, earliest or not, a span and a haystack in hex; the record adds
  the half match (pattern and offset), `null`, or the `MatchError`'s `Debug` text. Golden
  file `testdata/golden/dfa-search.jsonl`; corpus from a new `scripts/dfa-search-corpus.py`.
- Done when: `lake test -- automata-dfa` passes with 0 failed and at least 600 golden
  searches agree: `try_search_fwd` on the grapheme and the word DFA and `try_search_rev` on
  the reverse grapheme DFA, over ASCII, multi-byte scalars, combining sequences, flags (runs
  of regional indicators), CRLF, Hangul syllables, invalid UTF-8 at the start, in the middle
  and at the end, and the empty haystack; each also with a span that is not the whole
  haystack (so the look-behind byte and `eoi_fwd`'s `Some` branch are used) and with
  `earliest`; an unanchored search on these anchored-only DFAs gives Rust's error
  ("unanchored searches are not supported or enabled").

### P15.5 `[x]` bstr: grapheme clusters
- Depends on: P15.4
- Rust: `bstr-1.13.0/src/unicode/grapheme.rs` (`GraphemeIndices` `:122-176`,
  `decode_grapheme` `:195-227`), `src/unicode/fsm/grapheme_break_fwd.rs`,
  `src/ext_slice.rs` (`grapheme_indices`)
- Lean: `Leangrep/Bstr/Unicode/Grapheme.lean`: `decodeGrapheme` with its three branches in
  Rust's order (the ASCII pair shortcut, the anchored `try_search_fwd`, the lossy fallback
  through `Bstr.Utf8`'s `decode_lossy`) and `graphemeIndices` (forward only).
  `Leangrep/Bstr/Unicode/Fsm/GraphemeBreakFwd.lean`: the DFA, read once (a `Thunk`, as the
  Unicode tables) from the little-endian file embedded as hex text with `include_str`
  (D-007; Lean has no `include_bytes`). A new `scripts/gen-bstr-fsm.py` writes the hex file
  from `reference/` and stamps its hash into the module, as `gen-unicode-tables.py` does
  (Lake does not track `include_str` files). Add it to CLAUDE.md's command table.
- Not ported: `decode_last_grapheme`, `Graphemes`, the reverse and regional-indicator DFAs,
  words and sentences (ripgrep calls only `grapheme_indices().map(..)`,
  `crates/printer/src/standard.rs:1300`).
- Oracle: a `graphemes` subcommand (bstr with its `unicode` feature): one haystack in hex
  per line, the record lists each cluster's end offset. Corpus from a new
  `scripts/grapheme-corpus.py`, read from `reference/` (the class of each scalar from
  regex-syntax's `grapheme_cluster_break.rs` and the `Extended_Pictographic` table): every
  ordered pair of the 13 Grapheme_Cluster_Break values, Extended_Pictographic and "any
  other", two scalars for each; the triples that have their own rule (emoji ZWJ sequences,
  one to five regional indicators, Hangul L V T, a consonant, virama, consonant conjunct);
  ASCII with whitespace at each place the shortcut tests; invalid bytes before, inside and
  after a cluster. Golden file `testdata/golden/graphemes.jsonl`.
- Done when: `lake test -- bstr-grapheme` passes with 0 failed and at least 500 golden
  haystacks agree in every offset. PROGRESS.md records the time of the DFA's first use (the
  hex decoding and the validation of 546 states); above 20 ms it gets a performance note.
- Note (session 80): bstr's DFA has no rule GB9c. The reference gives `क्ष` (U+0915, U+094D,
  U+0937) the clusters 0..6 and 6..9, where Unicode 15.1 and later make it one cluster. So
  the DFA is not the current rules, and it is read, not rewritten (PR-3, D-024). The corpus
  must hold this case.

### P11.4b `[x]` Printer options B (listed here: P15.5 unblocks it)
- Depends on: P11.4a, P15.5
- `--max-columns-preview`: `write_exceeded_line`'s preview branch
  (`ripgrep/crates/printer/src/standard.rs:1290-1326`) in `Printer/Standard.lean`, over
  `graphemeIndices`; the flag's `update` in `Core/Flags/Defs.lean`.
- Done when: `testdata/diff/later-printer.sh` has at least 5 more cases with the flag (the
  one left in `later.sh` moves there) and prints `0 failed`; `flags` passes `defs.rs`'s
  `test_max_columns_preview`; the rgtests `f1078_max_columns_preview1`,
  `f1078_max_columns_preview2` and `f917_trim_max_columns_matches` print `0 failed`;
  `printer-standard` passes `max_columns_preview`, `max_columns_with_count_preview_no_match`,
  `max_columns_with_count_preview_one_match`, `max_columns_with_count_preview_two_matches`,
  `only_matching_max_columns_preview`, `replacement_max_columns_preview1` and
  `replacement_max_columns_preview2` (the two `*_preview_multi_line*` tests wait for P11.7);
  the two stub rows of PROGRESS.md that name P11.4b are gone. At least one case has a line
  whose cut would fall inside a combining sequence or an emoji ZWJ sequence, and one has
  invalid UTF-8 before the cut.
- Note (session 88): `later-printer.sh` has 19 more cases (81; one moved from `later.sh`).
  Also ported: rgtest `f917_trim_max_columns_normal` (same flag). The grapheme loop stops
  after `-M` clusters instead of segmenting the whole line.

### P15.6 `[x]` The NFA's byte classes
- Depends on: P15.1, P14.1
- Rust: `nfa/thompson/nfa.rs` (`byte_class_set` and `byte_classes` of `Inner`, `:1226`,
  `:1236`; `Inner::add` `:1357-1375`; `into_nfa` `:1273`; the accessors `:563`, `:598`; the
  last line of `Debug`, `:1483-1487`), `util/look.rs:837-897` (`add_to_byteset`)
- Lean: `Nfa/Thompson/Nfa.lean`: the two fields; `add` marks the range of every `ByteRange`
  and `Sparse` transition and calls `LookMatcher.addToByteset` for a look; `intoNfa` computes
  the classes; `toDebug` ends with Rust's "transition equivalence classes" line.
  `Util/Look.lean`: `addToByteset`.
- Oracle: the `nfa` subcommand stops removing that line; regenerate `nfa.jsonl`.
- Done when: `lake test -- automata-nfa` passes with 0 failed and 0 skipped against the
  regenerated file, every record's `debug` now ending in its class line (forward and reverse
  records alike); TESTING.md's `nfa.jsonl` table says so. No engine reads the classes yet.

### P15.7 `[x]` Determinizer states
- Depends on: P15.2
- Rust: `util/determinize/state.rs`; `LookSet::read_repr` and `write_repr`
  (`util/look.rs`), which the format uses and P3.2 left out
- Lean: `Util/Determinize/State.lean`: `State`, `StateBuilderEmpty`, `StateBuilderMatches`,
  `StateBuilderNFA` and their methods, over Rust's byte format (`state.rs:333-385`: one flag
  byte, `look_have` and `look_need` as four bytes each, an optional count and list of
  pattern IDs, then the NFA state IDs as zig-zag varint deltas), with `write_vari32`,
  `read_vari32`, `write_varu32`, `read_varu32`. Keep the format, although nothing serialises
  it: a state's byte length is its `memory_usage`, which the size limits of P16.1 count, and
  the bytes are the key of the determinizer's state cache. The three builder types stay
  three types (each a wrapper of the bytes); `Hashable` and `BEq` on `State` are those of its
  bytes.
- Done when: `lake test -- automata-determinize` passes with 0 failed: the five property
  tests of `state.rs` ported over `Tests.Rng` with 500 inputs each
  (`prop_state_read_write_nfa_state_ids`, `prop_state_read_write_pattern_ids`,
  `prop_state_read_write_nfa_state_and_pattern_ids`, `prop_read_write_varu32`,
  `prop_read_write_vari32`, the last two also at 0, 1, 127, 128, the largest and the
  smallest value); at least 15 checks of exact bytes: `State.dead` is nine zero bytes; a
  match state of pattern 0 alone sets only the match bit; patterns 0 then 1 are written as a
  count and both IDs; each flag setter; `look_have` and `look_need` round trips.

### P15.8 `[x]` Determinization: the transition function
- Depends on: P15.7, P14.1
- Rust: `util/determinize/mod.rs` (`next`, `epsilon_closure`, `add_nfa_states`,
  `set_lookbehind_from_start`), `util/sparse_set.rs` (`SparseSets`), `matches_unit` of
  `Transition` and `SparseTransitions` (`nfa/thompson/nfa.rs:1820`, `:1986`)
- Lean: `Util/Determinize.lean`, the four functions with Rust's signatures (the sets and
  the stack are passed in and returned); `SparseSets` in `Util/SparseSet.lean`; the two
  `matchesUnit` in `Nfa.lean`. No `Dense` NFA state (the port has none, P3.5).
- Test: Rust tests these functions only through its DFAs. Until P16.1 has one, the suite
  walks the states directly, which is what a lazy DFA does: from the start state of the
  search's configuration (`set_lookbehind_from_start`, `epsilon_closure`, `add_nfa_states`),
  one `next` per haystack byte, then one for the end of input. A state that `is_match`
  after the byte at index `i` means a match ending at `i` (matches are delayed by one byte);
  the walk keeps the last one, stops at the dead state (no NFA states), and stops at the
  first one for an `earliest` test. About 40 lines in `Tests/AutomataDeterminize.lean`, with
  a mirror image over a reverse NFA.
- Done when: `lake test -- automata-determinize` passes with 0 failed and
  - the forward walk gives the pattern and the end of the first expected match (or none)
    for every test of `testdata/regex/` that is not overlapping and not in `expensive`, and
    whose patterns compile; a test is skipped, and counted, when a pattern has a Unicode
    word boundary and the haystack is not ASCII (the rule of `tests/dfa/suite.rs:285-291`);
    at least 1,000 tests run (session 80 estimates that 1,041 run and 50 are skipped by
    that rule);
  - for each of those tests whose first match is not empty, the reverse walk (reverse NFA,
    `MatchKind.all`, anchored, over the test's span cut at the match's end) ends at the
    match's start, as `dfa::regex::Regex::try_search` computes it (`dfa/regex.rs:474-530`);
  - both walks use the test's match kind, line terminator and UTF-8 mode.
- Note (session 91): 1,045 forward walks, 650 reverse walks, 46 skipped. The reverse walk
  also runs for anchored tests, where Rust's `try_search` skips it. Five hand-written walks
  added (union order, Rust's `(?:\b|%)+` case).

---

## Phase 16: dense DFA, determinization into it, minimization

`dfa/dense.rs` is 2,140 code lines, much of it serialisation and its validation. The tasks
cut it by what can be tested: P16.1 builds a DFA and compares its printed form with the
reference; P16.2 searches with it over the regex suite; P16.3 minimises; P16.4 writes DFAs
out and converts them to sparse ones, which makes three files that bstr ships reproducible
byte for byte (D-024).

Nothing in `leangrep` runs a dense DFA after this phase: `meta` still searches with the
PikeVM (D-006). Putting the DFA into `meta` is a Phase 12 candidate.

### P16.1 `[x]` Dense DFA: tables and determinization
- Depends on: P15.8, P15.6, P15.4
- Rust: `dfa/dense.rs`: `Config` (`:74`, getters `:953-1040`, `overwrite` `:1043`),
  `Builder` (`:1133`, `build_from_nfa` `:1209-1283`), `DFA` (`:1394`), `initial` (`:1535`),
  the builder methods (`:2501-2600`), `shuffle` (`:2823`), `set_universal_starts` (`:2928`),
  the accessors (`:2966-3100`), `Debug` (`:3102`), the `Automaton` impl (`:3163`),
  `TransitionTable` (`:3309`), `StartTable` (`:3875`), `MatchStates` (`:4364`),
  `Flags::from_nfa`, `State` and its two iterators (`:4806-4980`), `BuildError` (`:4986`).
  `dfa/determinize.rs` (all). `dfa/remapper.rs` (all). `dfa/special.rs`'s builder half.
- Lean: `Dfa/Dense.lean`, `Dfa/Determinize.lean`, `Dfa/Remapper.lean`, `Dfa/Special.lean`.
  - A state ID is premultiplied as in Rust (index shifted left by `stride2`), so IDs printed
    with `{:#?}`, special ranges and serialised tables agree.
  - `Config` fields are `Option`s with Rust's defaults: `accelerate` true, `minimize` false,
    `match_kind` leftmost-first, `start_kind` both, `starts_for_each_pattern` false,
    `byte_classes` true, `unicode_word_boundary` false, `specialize_start_states` false, no
    quit bytes, no size limits. No `prefilter` field (Phase 12).
  - The determinizer's cache is a `Std.HashMap` from state to ID; it is only looked up,
    never iterated, so the order of states is the order of discovery, as in Rust. The
    frontier is a stack. The match map is ordered by state ID (`BTreeMap` in Rust).
  - `dfa_size_limit` counts table lengths (`dense.rs:1731`) and is exact with Rust's sizes.
    `determinize_size_limit` also counts the capacity of two `Vec`s
    (`determinize.rs`, `Runner::memory_usage`), which a Lean array does not have: count
    their lengths, mark it `ponytail:`, and keep the corpus's lines for that limit away from
    its boundary.
  - `STUB` until P16.2 and P16.3: `accelerate` and `minimize` set to true return an error.
- Oracle: regex-automata's `dfa-build` feature, and a `dfa` subcommand. A corpus line has
  options (`minimize`, `accelerate`, `anchored`, `unanchored`, `both`, `all`, `each`,
  `noclasses`, `uwb`, `specialize`, `reverse`, `quit=<byte>`, `lineterm=<byte>`,
  `utf8=false`, `dfa-size=<n>`, `det-size=<n>`) and tab-separated patterns; the record has
  the `Debug` form's length and FNV-1a hash (verbatim when under 2,000 bytes), the state
  length, or the build error's text. Corpus `scripts/dfa-corpus.txt`, written by hand; new
  lines at the end. Golden file `testdata/golden/dfa.jsonl`.
- Done when: `lake test -- automata-dfa` passes with 0 failed and
  - at least 80 corpus lines with `accelerate` off agree with their records: the patterns of
    `nfa-corpus.txt` that have no Unicode word boundary; each start kind; `all`; `each` with
    three patterns; `noclasses`; `reverse`; each line anchor and word assertion under every
    start configuration it distinguishes (`(?m)^a$`, `(?mR)^a$`, `\ba\b` with `uwb`,
    `(?-u)\ba\b`, a line terminator that is a word byte); `quit`; an empty pattern list;
    `[a&&b]` (it cannot match: only dead states); a pattern whose only match is empty;
  - `errors_with_unicode_word_boundary` of `dense.rs` ported, and at least 4 size-limit lines
    (two that fail and two that build, for each limit) agreeing with Rust's error text;
  - `DFA.alwaysMatch` and `DFA.neverMatch` search as their doc examples say.

### P16.2 `[x]` Dense DFA: acceleration, the two-DFA regex, the regex suite
- Depends on: P16.1
- Rust: `dfa/dense.rs` `accelerate` (`:2604-2820`) and `State::accelerate` (`:4851`);
  `dfa/accel.rs` (`Accels`, `Accel`); `dfa/regex.rs` (`Regex`, `Builder`, `try_search`
  `:474`, `FindMatches`); `tests/dfa/suite.rs`, `tests/dfa/api.rs`
- Lean: the rest of `Dfa/Accel.lean` and of `Dfa/Dense.lean`'s `accelerate`;
  `Dfa/Regex.lean` (a forward DFA and a reverse one built as `Builder::build_many` does,
  `regex.rs:729-747`: the reverse DFA anchored, `MatchKind.all`, no specialised starts, from
  the reverse NFA); the iterator over `Util/Iter.lean`.
- Regex suite: `Tests/RegexSuite.lean` gets engines named after the Rust tests, each built as
  `tests/dfa/suite.rs` builds it (`configure_regex_builder`, `:342-375`; expansions `is_match`
  and `find`): `dfa-unminimized_default`, `dfa-unminimized_specialized_start_states`,
  `dfa-unminimized_no_byte_class`. Skips, each counted: overlapping tests (as for the
  PikeVM), tests named `expensive`, and the Unicode word boundary rule of P15.8.
  Not ported: the two `*_prefilter` tests (prefilters, Phase 12), `unminimized_nfa_shrink`
  (`range_trie.rs`, D-024), and `which` (overlapping only).
- Done when: `lake test -- regex` passes with 0 failed for the three engines, each running
  at least 1,000 tests, the counts in PROGRESS.md; a test left out for run time is named
  there; `lake test -- automata-dfa` passes with `quit_fwd` (its first assertion; the second
  is an overlapping search), `quit_rev`, `unicode_word_implicitly_works` of `api.rs` and
  `heuristic_unicode_reverse` of `dense.rs` ported (not `quit_panics`: Rust panics in the
  `quit` setter, `dense.rs:667-673`, and the Lean configuration is a structure update), and
  at least 30 more corpus lines of `dfa-corpus.txt` with `accelerate` on (its default)
  agreeing: states that loop on all but one, two and three bytes, accelerated match states,
  accelerated start states, and none. The `accelerate` stub is gone.

### P16.3 `[x]` Minimization
- Depends on: P16.2
- Rust: `dfa/minimize.rs`; `tests/dfa/regression.rs`
- Lean: `Dfa/Minimize.lean`: Hopcroft's algorithm as Rust writes it. `StateSet` is a sorted
  `Array StateID` with value semantics: Rust shares sets through `Rc<RefCell<..>>`, but only
  ever mutates a set nobody else holds, and `find_waiting` compares contents. Keep Rust's
  order of everything (the initial partitions from an ordered map of pattern lists, then the
  non-matching states, then the quit state; `waiting` as a stack; the smaller half pushed):
  the numbering of the minimal states follows from it, and P16.4 compares bytes.
- Done when: `lake test -- regex` passes with 0 failed for engines `dfa-minimized_default`
  and `dfa-minimized_no_byte_class` (at least 1,000 tests each); `automata-dfa` passes with
  `minimize_sets_correct_match_states` of `regression.rs` ported and at least 40 `minimize`
  lines of `dfa-corpus.txt` agreeing, among them every line of P16.1 that has a match state,
  several patterns that share match states, and `\w+`, `\s+` and
  `\p{gcb=Regional_Indicator}` forward and reverse. The `minimize` stub is gone.

### P16.4 `[x]` Serialisation and the sparse conversion
- Depends on: P16.3
- Rust: `dfa/dense.rs` `write_to` (`:2453`) and each table's `write_to` and `write_to_len`;
  `to_sparse` (`:1762`); `dfa/sparse.rs` `from_dense` (`:226-405`),
  `StartTable::from_dense_dfa` (`:1845`), `write_to` (`:786`) with `Transitions`,
  `StartTable` and `State`; the writers of `util/wire.rs`, `util/alphabet.rs`,
  `util/start.rs`, `dfa/special.rs`, `dfa/start.rs`, `dfa/accel.rs`, `Flags`
- Lean: `toBytes` for both DFAs (little-endian; no padding in front, a `ByteArray` has no
  alignment), `Dense.DFA.toSparse`, `Dfa/Regex.lean`'s `buildManySparse`.
- Not ported: the dense reader (`dense::DFA::from_bytes` and each table's `validate`):
  nothing here reads a dense file. So `roundtrip_never_match`, `roundtrip_always_match`,
  `regression_validation_order`, `regression_start_state_not_match` of `dense.rs` and the
  suite test `serialization_unminimized_default` are not ported; say so in PROGRESS.md.
- Done when:
  - `lake test -- automata-dfa` passes with 0 failed, and three DFAs built here equal, byte
    for byte, the files bstr ships (copied to `testdata/dfa/` by P15.3's script), each with
    `minimize`, anchored starts and every other option at its default:
    `whitespace_anchored_fwd.littleendian.dfa` from `\s+`,
    `whitespace_anchored_rev.littleendian.dfa` from `\s+` in reverse, and
    `regional_indicator_rev.littleendian.dfa` from `\p{gcb=Regional_Indicator}` in reverse
    (the reference builder reproduces all three, session 80);
  - the oracle's `dfa` records gain the length and hash of `to_bytes_little_endian` for the
    dense DFA (after its padding) and for its sparse form, and every line of
    `dfa-corpus.txt` agrees in both;
  - `heuristic_unicode_forward`, `heuristic_unicode_reverse` and
    `regression_start_state_not_match` of `sparse.rs` and `universal_start_search` of
    `api.rs` ported;
  - `lake test -- regex` passes with 0 failed for engines `dfa-sparse_unminimized_default`
    and `dfa-sparse_serialization_unminimized_default` (the latter through P15.3's
    `from_bytes`), at least 1,000 tests each.
- Note: `simple_word_fwd.littleendian.dfa` (sparse, from `\w`) is not a target: the
  reference builder does not reproduce it (session 80; why was not looked into). bstr's
  other sparse files were built from regexes the crate does not contain.
- Note (session 95): all 389 records of a built DFA agree in both serialisations; the
  sparse engines run 1,008 tests each. Also ported: a sparse round trip (read back, the DFA
  writes the same bytes).

---

## Phase 11: later tier

Ordered by expected value. Each task implements the flags, adds
`testdata/diff/later-<feature>.sh` (moving the matching cases out of `later.sh`), and ports the
`rgtest!` cases that needed those flags. "Done when" for each: its case file and the newly
ported rgtests print `0 failed`, plus the unit tests named.

- **P11.1 `[x]` Colour A.** `termcolor-1.4.1/src/lib.rs` (ANSI writer),
  `crates/printer/src/color.rs` (`ColorSpecs`, `--colors` parsing). Done when:
  `lake test -- printer-color` passes with at least 30 checks of spec parsing and escape
  sequences. Depends on: P9.5.
  Note (session 76): 126 checks. Nothing uses the two modules yet: the printers, `Output` and
  the flags get colour in P11.2, which is where `Printer/Api.lean` changes (its header
  announces the additions).
  Note (session 77): session 76 also ported termcolor's `Buffer`, expecting `Output` to
  need it. It did not (a field in `Output` was the smaller, additive change, and rg uses
  `Buffer` only in its parallel search), so P11.2 removed it with its 4 checks: 122.
- **P11.2 `[x]` Colour B.** Colouring in the Standard and Summary printers, `--color`,
  `--colors`, `-p`. At least 25 cases, all with `--color always`. Depends on: P11.1.
  Note (session 77): `testdata/diff/later-color.sh` has 107 cases, 79 of them with
  `--color always` (the others use `ansi`, `-p`, `never`, `auto`, or are errors). The path
  printer (`--files`) is coloured too. Ported rgtests: `r428_unrecognized_style` and `r599`.
  `r428_color_context_path` needs skip-tier `--hyperlink-format=` (Q-11), and
  `f917_trim_max_columns_matches` needs P11.4's flags. `later.sh` had no colour case to
  move. `Printer/Api.lean` gained `colors` in both configurations and `ansi` in `Output`,
  as its header announced. The multi-line colour paths come with P11.7.
- **P11.3 `[x]` Replace.** `-r` with capture interpolation, alone, with `-o` and with context.
  At least 20 cases. Depends on: P9.5.
  Note (session 78): `testdata/diff/later-replace.sh` has 39 cases. Ported rgtests: `replace`,
  `replace_groups`, `replace_named_groups`, `replace_with_only_matching`,
  `r568_leading_hyphen_option_args` (all three commands), `r1739_replacement_lineterm_match`,
  and `r2480`'s `--replace` command. `f129_replace` and `f1078_max_columns_preview2` also
  need `-M` (P11.4). `standard.rs` tests: `replacement`, `replacement_passthru`,
  `replacement_max_columns`, `replacement_only_matching`, `replacement_per_match`, and the
  second half of `regression_crlf_preserve`; `replacement_max_columns_preview1/2` wait for
  P11.4 and `replacement_multi_line*` for P11.7. `Printer/Api.lean`'s `sinkImpl` gained
  `[Matcher.Captures Caps]` (DECISIONS.md PR-2, A-11). `later.sh` had no replace case.
- **P11.4 Printer options.** Split in session 79 into P11.4a and P11.4b:
  `--max-columns-preview` needs bstr's grapheme segmentation, which bstr runs on a precompiled
  DFA (DECISIONS.md PR-3). The original line asked for at least 40 cases and the 12
  `standard.rs` tests below; the two parts share them out. The `-M`, `--trim`, `-b` and
  per-match paths of `Printer/Standard.lean` were ported in P6.2 and have no test until these
  (P10R.8).
- **P11.4a `[x]` Printer options A.** `-b`, `--vimgrep`, `--trim`, `-M`, `-0`, the four
  separator flags (`--context-separator`, `--field-context-separator`,
  `--field-match-separator`, `--path-separator`), with `crates/cli/src/escape.rs`. Done when:
  `testdata/diff/later-printer.sh` has at least 35 cases and prints `0 failed`, the rgtests
  of these flags print `0 failed`, `lake test -- cli-escape` passes `escape.rs`'s tests, `flags`
  passes the `defs.rs` tests of the nine flags, and `printer-standard` passes `trim_ascii`,
  `trim_ascii_with_line_term`, `byte_offset`, `max_columns`, `max_columns_with_count`,
  `only_matching_max_columns`, `per_match`. Depends on: P9.5.
  Note (session 79): `testdata/diff/later-printer.sh` has 62 cases (2 moved from `later.sh`).
  Ported rgtests: 25 (`byte_offset_only_matching`, the three `vimgrep*`, the five `f89_*`,
  `f129_matches`, `f129_context`, `f129_replace`, `f275_pathsep`,
  `f419_zero_as_shortcut_for_null`, `f917_trim`, `f917_trim_match`, the two `f1842_*`, the five
  `*context_sep*` but `context_sep_default`, `r105_part1`). `cli-escape` has escape.rs's 11
  tests (27 checks). No printer code changed: the P6.2 paths passed as ported.
- **P11.4b Printer options B: listed in Phase 15, after P15.5.** `--max-columns-preview`
  with bstr's grapheme segmentation. The user chose to read bstr's own DFA (A-12, PR-3
  option A), which Phase 15 makes possible; the task and its "done when" line are there,
  under the same id.
### P11.5 to P11.8: search options, multi-line, JSON and stats

Specified in session 96 at the user's request (DECISIONS.md A-14), from the reference; D-025
records what was read and checked, and why each choice below was made. They replace four
one-line tasks of session 0. P11.8 is two tasks, P11.8a and P11.8b (rule 7: four new
modules, a change to `Printer/Api.lean` and a new harness mode do not fit one session).

What session 96 found already ported, so these tasks do not redo it: `HiArgs` passes every
option below to the matcher, the searcher and the printers as `hiargs.rs` does
(`matcher_rust` `:461-514`, `searcher` `:711-747`, `printer` `:561-592`, `printer_summary`
`:650-667`, the `-v --count-matches` and `-o --count` rewrites `:127-139`, no binary
detection with `--null-data` `:1160`); grep-regex has `crlf`, `unicode`, `size_limit` and
`dfa_size_limit`; the searcher has CRLF and NUL terminators, passthru and
`stop_on_nonmatch` (P5.3, untested), and `multi_line_with_matcher`; the summary printer has
`CountMatches`, `exclude_zero` and its multi-line match count; `find_iter_at_in_context` has
its `MAX_LOOK_AHEAD` window for multi-line; the `update`s of `--passthru`,
`--count-matches` and `--json` exist (the flags are still rejected).

Rust paths in these tasks are under `reference/ripgrep/crates/` unless they name a crate.

### P11.5 `[x]` Search options
- Depends on: P9.5
- Flags: `--crlf`, `--null-data`, `--passthru` (alias `--passthrough`),
  `--stop-on-nonmatch`, `--count-matches`, `--include-zero`, `--no-unicode`,
  `--regex-size-limit`, `--dfa-size-limit`.
- Rust: `core/flags/defs.rs`, the `update` of `CountMatches` (`:1322`), `Crlf` (`:1382`),
  `DfaSizeLimit` (`:1506`), `IncludeZero` (`:3330`), `Multiline` (`:4126`, for a test below),
  `NoPcre2Unicode` (`:4784`, for a test below), `NoUnicode` (`:4886`), `NullData` (`:5014`),
  `Passthru` (`:5275`), `RegexSizeLimit` (`:5764`), `StopOnNonmatch` (`:6572`), and
  `convert::human_readable_u64`, `human_readable_usize` (`:7602-7613`); `cli/src/human.rs`
  (all).
- Lean:
  - `Leangrep/Cli/Human.lean` (was planned for P11.9, now P11.9a, which uses it for
    `--max-filesize`):
    `ParseSizeError` with its three kinds and Rust's `Display` text (`human.rs:44-62`),
    `parseHumanReadableSize`. The `u64` bounds are explicit, since `Nat` has none: digits
    worth 2^64 or more are Rust's `InvalidInt` error, a product of 2^64 or more is
    `Overflow`.
  - `Core/Flags/Defs.lean`: the seven `STUB` updates (`crlf`, `dfaSizeLimit`, `includeZero`,
    `noUnicode`, `nullData`, `regexSizeLimit`, `stopOnNonmatch`) as Rust writes them, with
    `human_readable_usize` (`usize` is 64 bits here, so its "size is too big" branch cannot
    fire; keep it). `supported := true` for the nine flags. Two more updates, for the
    `defs.rs` tests below, while their flags stay rejected: `multiline` (Rust's sets
    `stop_on_nonmatch` to false; `-U` waits for P11.7) and `noPcre2Unicode` (Rust's sets
    `no_unicode`; the flag is skip tier).
  - `--dfa-size-limit` is accepted and changes nothing: its value reaches
    `hybridCacheCapacity`, which no engine reads (D-024). rg's output does not depend on it
    either (D-025).
  - `Searcher/Core.lean`: its header loses the note that `stop_on_nonmatch` is untested.
- Tests:
  - `lake test -- cli-human` (new suite): the 8 tests of `human.rs`, and two bound checks
    (`18446744073709551616` and `18014398509481984K`, both errors).
  - `lake test -- flags`: `test_count_matches`, `test_crlf`, `test_dfa_size_limit`,
    `test_include_zero`, `test_no_unicode` (with its `--pcre2-unicode` lines),
    `test_null_data`, `test_passthru`, `test_regex_size_limit`, `test_stop_on_nonmatch` (with
    its `-U` and `--no-multiline` lines).
  - `testdata/diff/later-search.sh`, with the two cases of `later.sh` these flags need
    (`--crlf`, `--no-unicode`; `later.sh` keeps its `-L` case). Every flag alone and with the
    options it touches:
    - `--crlf`: `$` before `\r\n` and before a lone `\n`, `^` after `\r\n`, never between
      `\r` and `\n`; `-o`, `-n`, `-c`, `-v`, `-x`, `-w`, `-r`, `-C1`, `--color always` (the
      `r1765` path); a file with a lone `\r`; `--crlf --null-data` and the reverse order;
      `--no-crlf`.
    - `--null-data`: NUL-separated records with `-n`, `-c`, `-o`, `-v`, `-x` (`r2658`),
      context; NUL bytes are not binary then; a `\n` inside a record does not end it, but
      `.` still does not match it (`a.b` against `a\nb`: no match) and `^` still matches
      after it (`^bar` finds the record `foo\nbar`; both seen on rg in session 96); a file
      without NUL is one record.
    - `--passthru` and `--passthrough`: with `-n`, `-o`, `-c`, `-r`, `-v`, `-m1`,
      `--color always`; its order against `-A`, `-B`, `-C` (`r1868`).
    - `--stop-on-nonmatch`: the search stops at the first non-matching line after a match;
      with `-c`, `-v`, `-A1`, several files.
    - `--count-matches`: several matches on a line, with `-v` (counts lines), `-o -c`
      (counts matches), `-m1`, `--include-zero`, `-H`, `--no-filename`, an empty pattern,
      several files.
    - `--include-zero`: with `-c` over a directory, with `--count-matches`,
      `--no-include-zero` after it, with `-l` (no effect).
    - `--no-unicode`: `\w`, `\d`, `\s`, `.` on non-ASCII and on invalid UTF-8; `-i` folds
      ASCII only (`Δ` against `δ`); `-w`; `\pL` (an error, exit 2); `--unicode` after it.
    - `--regex-size-limit`: `10K` with `[0-9]\w+` (exit 2); `1M`, `1G`; a pattern at its
      boundary, the smallest limit at which rg builds it found by bisection and that limit
      less one, so the two binaries agree at the byte; invalid values (`10T`, `abc`, the
      empty string, `99999999999999999999`, `9999999999999999G`), each exit 2.
    - `--dfa-size-limit`: `10` (`f362`), `0`, `9G`, and the same invalid values.
  - rgtests, 16: `count_matches`, `count_matches_inverted`, `include_zero`,
    `include_zero_override` (`misc.rs`); `f362_dfa_size_limit`,
    `f362_exceeds_regex_size_limit`, `f416_crlf`, `f416_crlf_only_matching`, `f740_passthru`
    (five of its six commands; the one with `-f` waits for P11.11, now P11.11a), `f993_null_data`,
    `no_unicode`, `stop_on_nonmatch` (`feature.rs`, the only Rust test of the option, which
    P10R.8 asked for); `r1765`, `r1868_context_passthru_override`, `r2574`,
    `r2658_null_data_line_regexp` (`regression.rs`).
  - D-022 reaches `--count-matches`, which counts what `-o` prints: rg prints `2` for
    `--count-matches -e '(?:\w+\.)?\.' f` on `bar..` (checked in session 96), where the port's
    `-o` finds one match. Run it, and add a row to TESTING.md "Known divergences" with what
    each binary printed. No case file holds a D-022 pattern.
- Done when: `later-search.sh` prints `0 failed` with at least 45 cases; the 16 rgtests
  print `0 failed`; `cli-human` and `flags` pass the tests above; the `STUB` row of
  PROGRESS.md that names P11.5 is gone; TESTING.md has the `--count-matches` row.
- Note (session 97): `later-search.sh` has 110 cases (2 moved from `later.sh`), with the
  `--regex-size-limit` boundary of five patterns found by bisection on rg, which the port
  meets to the byte. The probes found one more divergence: rg never checks the size limit
  for a pattern of exact literals, which it searches without an NFA (D-026, a TESTING.md
  row; no case uses such a pattern with the flag). The 16 rgtests: 27 commands. `cli-human`
  has the 8 tests and 4 bound checks (the two errors and the largest values that fit).

### P11.6 `[x]` Multi-line A: the searcher's `MultiLine` strategy
- Depends on: P5.7
- Rust: `searcher/src/searcher/glue.rs:142-351` (`MultiLine`: `new`, `run`, `sink`,
  `sink_matched_inverted`, `sink_matched`, `sink_context`, `find`, `advance`,
  `byte_count`); `searcher/src/searcher/core.rs` `matched` (`:99-105`) and `find`
  (`:124-139`); `searcher/src/searcher/mod.rs`, the multi-line branches of
  `search_file_maybe_path` (`:696-708`), `search_reader` (`:746-757`) and `search_slice`
  (`:788-790`), `fill_multi_line_buffer_from_file` (`:940-969`),
  `fill_multi_line_buffer_from_reader` (`:975-1033`); `alloc_error`
  (`searcher/src/line_buffer.rs:37`).
- Lean:
  - `Searcher/Core.lean`: `find` (it stops at the match limit and counts the match) and
    `matched`.
  - `Searcher/Glue.lean`: `MultiLine`, in Rust's order and written as `SliceByLine` is: a
    `CoreM` loop with fuel `slice.size + 1`, since every round moves `pos` forward (a match
    to its end, an empty match one byte further, no match to the end of the slice). Two
    points of Rust's behaviour to keep (D-025):
    - `find` searches `slice.extract pos slice.size`, as Rust searches `&slice[pos..]`, not
      `findAt` on the whole slice: look-around at `pos` sees the start of a haystack, so
      `^`, `\A` and `\b` can match right after a previous match in the middle of a line.
      Each search copies the rest of the slice, quadratic in the matches of one file: add
      this to PROGRESS.md "Sub-slice copies" with a `ponytail:` marker.
    - Binary detection looks at the first `DEFAULT_BUFFER_CAPACITY` bytes only (`run`): a
      NUL byte after them is never seen.
  - `Leangrep/Searcher.lean`: `fillMultiLineBufferFromReader`: without a heap limit, read to
    the end; with one, Rust's loop (a buffer of `min(DEFAULT_BUFFER_CAPACITY, limit)`,
    doubled up to the limit, `alloc_error` when a full buffer cannot grow), so an input of
    exactly `heap_limit` bytes fails, which `big_error_multi_line` and the `1 +` in
    `minimal_heap_limit` rely on. The multi-line branches of `searchReaderWith` (reading
    through `BomReader`, Rust's decoder; the line buffer is returned untouched, as Rust does
    not use it) and `searchSlice`; both `STUB`s and the header's note go. No
    `multi_line_buffer` field: Rust clears it at every fill, so only its allocation is kept
    between searches.
  - `Searcher/IO.lean`: its header says that a file in multi-line mode is read whole through
    `searchReaderWith`; Rust's `fill_multi_line_buffer_from_file` reads the same bytes into
    a buffer allocated at the file's size.
  - `Tests/SearcherGlue.lean`: both strategies take every configuration; ports
    `multi_line_overlap1`, `multi_line_overlap2`, `big_error_multi_line`.
- Not reachable from `leangrep`: `-U` stays rejected until P11.7, and nothing else sets
  `multi_line`.
- Done when: `lake test -- searcher` passes with 0 failed, and `searcher-glue` with 0 skipped
  (287 today: the three tests, and 284 pairs of a `multiline-*` configuration of
  `testutil.rs` with a strategy, `searchReader` or `searchSlice`, the `-heaplimit` ones
  included);
  PROGRESS.md records the run time of `searcher-glue` before and after; the `STUB` row of
  `Leangrep/Searcher.lean` is gone.
- Note (session 98): `searcher-glue` ran 536 passed, 287 skipped before and runs 839 passed,
  0 skipped after: the 284 pairs, the 3 tests (9 checks: two of the overlap tests run 4
  configuration and strategy pairs each), and 10 checks of its own (the heap limit at the
  input's size and one more, `\A` right after the previous match, binary detection past 64 KiB
  in a match and out of one, the size of each report for adjacent and for separate matches).
  Times: PROGRESS.md. `Strategy.handles` and `SearcherTester.skipped` are gone from
  `Tests/SearcherUtil.lean`. D-025 gained two facts found on rg (a NUL inside a matched range
  is seen; a pattern that cannot match `\n` is not searched as multi-line even with `-U`).

### P11.7 `[x]` Multi-line B: printer and flags
- Depends on: P11.6, P11.5 (`r2094` needs `--passthru`), P11.4b (two of the tests below need
  `--max-columns-preview`)
- Flags: `-U/--multiline`, `--multiline-dotall`.
- Rust: `printer/src/standard.rs`: `sink` (`:928-943`), `sink_fast_multi_line`
  (`:969-992`), `sink_slow_multi_line` (`:1029-1062`), `sink_slow_multi_line_only_matching`
  (`:1064-1113`), `sink_slow_multi_per_match` (`:1115-1174`); `core/flags/defs.rs`
  `Multiline` (`:4126`), `MultilineDotall` (`:4214`).
- Lean:
  - `Printer/Standard.lean`: the four functions in Rust's order, after `sinkFast` and
    `sinkSlow`; `sink` as Rust's; the `STUB` and its header line go. They call the existing
    `writeColoredMatches` and `writeExceededLine`, carrying the match index from line to
    line as Rust carries `&mut midx`.
  - `Core/Flags/Defs.lean`: `multilineDotall`'s update; `supported := true` for both flags
    (`multiline`'s update comes with P11.5).
- Tests:
  - `lake test -- printer-standard`: the 28 multi-line tests of `standard.rs`:
    `byte_offset_multi_line`, `column_number_multi_line`, `invert_context_multi_line`,
    `invert_context_only_matching_multi_line`, `invert_multi_line`,
    `line_number_multi_line`, `max_columns_multi_line`, `max_columns_multi_line_preview`,
    `max_matches_multi_line1` to `4`, `only_matching_max_columns_multi_line1` and `2`,
    `only_matching_max_columns_preview_multi_line1` and `2`, `only_matching_multi_line1`
    and `2`, `per_match_multi_line1` to `3`, `per_match_multi_line1_only_first_line` to
    `per_match_multi_line3_only_first_line`, `replacement_multi_line`,
    `replacement_multi_line_combine_lines`, `replacement_multi_line_diff_line_term`,
    `trim_ascii_multi_line`. After them only `reports_stats` and `reports_stats_multiple`
    (P11.8a) are not ported.
  - `lake test -- flags`: `test_multiline`, `test_multiline_dotall`.
  - `testdata/diff/later-multiline.sh`: matches over two and three lines; adjacent matches
    sharing a line (one block, not two); `-n`, `--column`, `-b`, `-o`, `--vimgrep` (first
    line only, `r1866`), `-r` (also with `$0` holding `\n`), `-v`, `-A`, `-B`, `-C`,
    `--passthru`, `-m`, `-c`, `--count-matches`, `-l`, `-q`, `--color always` on matches
    over lines, `-M` with and without `--max-columns-preview`, `--trim`; `--crlf -U` and
    `--null-data -U` (the matcher has no line terminator then); `--multiline-dotall`, its
    negation and `(?s)`; `-U` with a pattern that cannot match `\n` (the line strategy runs,
    `multi_line_with_matcher`); `^` and `\b` right after a previous match in the middle of a
    line (the sub-slice rule of P11.6); a last line without a newline; an empty match at the
    end of the file; stdin; `--stop-on-nonmatch -U` and `-U --stop-on-nonmatch` (the last
    one wins); `-U --no-multiline`; `testdata/rgtest-data/sherlock-nul.txt` with a match
    after its NUL byte, found in a directory and named as a path (the NUL lies past the
    first 64 KiB, so rg prints that match); `-U` with `--json` waits for P11.8b.
  - rgtests, 20: `rgtest-multiline.sh` (new) with all 8 of `tests/multiline.rs`;
    `f416_crlf_multiline`, `f917_trim_multi_standard`,
    `f917_trim_max_columns_multi_standard`, `f917_trim_max_columns_multi_only_matching`,
    `f917_trim_max_columns_multi_per_match` (`feature.rs`); `r1311_multi_line_term_replace`,
    `r1866`, `r1878` (its `--mmap` commands run, ignored as D-009 says), `r2094`, `r2095`,
    `r2208`, `r3180_look_around_panic` (`regression.rs`).
  - D-022 with `-U`: once a match can cross lines, its bounds decide which lines are
    printed. Run TESTING.md's D-022 commands with `-U`, and one whose `ReverseSuffix` match
    would start on an earlier line than the leftmost-first one; add a row for each
    difference.
- Done when: `later-multiline.sh` prints `0 failed` with at least 45 cases; the 20 rgtests
  print `0 failed`; `printer-standard` and `flags` pass the tests above; the `STUB` rows of
  PROGRESS.md that name P11.7 are gone.
- If it does not fit one session (rule 7): the printer and its 28 tests first, the flags
  and the case files second.
- Note (session 99): it fitted one session. `later-multiline.sh` has 162 cases, the rgtest
  files 20 (8 in the new `rgtest-multiline.sh`, 5 in `rgtest-feature.sh`, 7 in
  `rgtest-regression.sh`), and `printer-standard` runs 100 checks, the 28 included. The D-022
  commands with `-U` agree with the single-line rows already in TESTING.md (`-o` and
  `--column`), and a pattern whose reverse-search match starts on a *later* line than the
  leftmost-first one (the direction `ReverseSuffix` allows; the task line said earlier) makes
  rg print other lines: four new rows in TESTING.md "Known divergences", none in a case file.
  `write_exceeded_line` returns the match index, since `sink_slow_multi_line` carries it from
  line to line.

### P11.8 JSON and stats: split into P11.8a and P11.8b (session 96)

Both read a clock in the printer's sinks, which the pure core could not do: DECISIONS.md
PR-4, accepted as its option A (A-15), gives the sinks a clock class. The elapsed times
differ from run to run, so P11.8a adds a comparison mode to `scripts/difftest.sh` that
normalises them and nothing else.

### P11.8a `[x]` Stats
- Depends on: P9.5, P11.7 (one case uses `-U`)
- Flag: `--stats`.
- Rust: `printer/src/stats.rs` (all); `printer/src/util.rs:372-388` (`NiceDuration` and its
  `Display`); the statistics of `standard.rs` (`sink` and `sink_with_path` `:515-575`
  create a `Stats` when `stats` is set, `stats` `:692`, `matched` `:780-783`, `begin`
  `:841-847`, `finish` `:849-866`) and of `summary.rs` (`sink` `:390-446`, `stats`
  `:529`, `matched` `:633-672`, `begin` `:696-708`, and `finish` from `:710`);
  `core/search.rs` (`SearchResult` `:171-188`, `stats` from each printer's sink
  `:380-447`); `core/main.rs` `search` (`:107-151`: `started_at`, the sum, `print_stats`)
  and `print_stats` (`:434-482`, the branch that is not JSON); `core/flags/hiargs.rs`
  `stats` (`:1250-1258`); `core/flags/defs.rs` `Stats` (`:6516`).
- Lean:
  - `Printer/Stats.lean` (new): `Stats` (counts as `Nat`, `elapsed` as a `NiceDuration`),
    its getters, `add_*`, and `+` (Rust's four `Add` and `AddAssign` impls are one `add`).
  - `Printer/Util.lean`: `NiceDuration` (nanoseconds) and its `Display`, `{:0.6}s`:
    seconds and six decimals, rounded to the nearest microsecond. Rust formats the `f64`
    `secs + nanos / 1e9`, which can round the other way when the seventh decimal is a 5;
    mark it `ponytail:` (the difftests normalise every time, D-025).
  - The clock (PR-4 option A, A-15; D-005 "Clock"): `class MonadClock m` with
    `monoNanosNow : m Nat` in `Printer/Stats.lean`; `instance : MonadClock IO`
    (`IO.monoNanosNow`) in a new `Printer/IO.lean`; an `Id` instance that returns 0, for the
    tests that run sinks in `Id`. A sink reads the clock in `begin` (Rust sets `start_time`
    there in all three sinks; the value it sets when the sink is made is always overwritten
    before a search) and in `finish`.
  - `Printer/Standard.lean`, `Printer/Summary.lean`: `stats : Option Stats` in both sinks
    (the summary sink's `Option Nat` becomes it) with Rust's updates; `stats` getters.
    `Printer/Api.lean`: `PrinterApi.stats` (announced in its header) and the clock binder
    on `sinkImpl` (PR-4).
  - `Core/Flags/HiArgs.lean`: `stats : Option Stats` (Rust's type; a `Bool` today).
    `Core/Search.lean`: `SearchResult.stats`. `Core/Main.lean`: `started_at` from
    `IO.monoNanosNow`, the sum over searches, and `print_stats` for the standard and
    summary modes (an empty line first; both times as `{:0.6}`); its JSON branch is P11.8b.
    `Core/Flags/Defs.lean`: `stats`'s update, `supported := true`.
  - `scripts/difftest.sh`: `t_timed ARGS...`, like `t` except that both stdouts go through
    one normaliser before they are compared. It replaces the number in lines
    `^[0-9]+\.[0-9]{6} seconds spent searching$` and `^[0-9]+\.[0-9]{6} seconds total$`,
    and the values of every JSON duration object, in its two key orders:
    `"secs":<digits>,"nanos":<1 to 9 digits>,"human":"<digits>.<6 digits>s"` (printer
    messages) and `"human":…,"nanos":…,"secs":…` (the summary, P11.8b). Byte counts, match
    counts and the shape of every line are still compared exactly. TESTING.md section 4
    documents it. Check the mode as P10R.1 checked the harness: with `LEANGREP` set to rg,
    every `t_timed` case passes three runs in a row.
- Tests:
  - `printer-standard`: `reports_stats`, `reports_stats_multiple`, run in `IO` (they check
    that the elapsed time is above zero).
  - `printer-summary`: `quiet_with_stats`.
  - `printer-util`: `NiceDuration` of 0, 36,296 ns (`0.000036s`), 1.5 s (`1.500000s`) and
    61 s plus 1 ns (`61.000000s`).
  - `flags`: `test_stats`.
  - `testdata/diff/later-stats.sh`, every case through `t_timed`: `--stats` on one file, on
    a directory, with `--heading`, `-A2`, `--color always` (colour escapes are not counted
    in `bytes printed`, `counter.rs`), `-c`, `--count-matches`, `-l`,
    `--files-without-match`, `-q` (every file is searched: statistics turn off
    `quit_after_match`), `-m1`, `-v`, a binary file (bytes searched stop at the NUL byte),
    no match, nothing searched (every file ignored), `--files --stats` (no statistics
    outside the search modes), `-U`, `--no-stats` after it.
  - rgtests, 5, through `t_timed`: `f411_single_threaded_search_stats`,
    `f411_single_threaded_quiet_search_stats`, `f411_parallel_quiet_search_stats` (with its
    `-j2`: it prints only statistics), `f411_parallel_search_stats` without `-j2` (its two
    files print in an order that changes between rg runs; D-025),
    `r2944_incorrect_bytes_searched`.
- Done when: `later-stats.sh` prints `0 failed` with at least 18 cases; the 5 rgtests
  print `0 failed`; the unit tests above pass; the `stats` `STUB` row of PROGRESS.md is gone;
  PROGRESS.md records the time of `-n the reference/ripgrep/crates` before and after (two
  clock reads per file).
- Note (session 100): done as written, with three additions. `t_stdin_timed FILE ARGS...` (the
  stdin cases of `later-stats.sh` need it; `t_timed` has no stdin), `LineIter.count` in
  `Searcher/Lines.lean` (Rust's `mat.lines().count()` without copying each line; 5 checks in
  `searcher-lines`), and multi-line checks of `matched_lines` in `printer-standard` and
  `printer-summary` (Rust's tests have none: only a multi-line match counts more than one
  line, and a mutation making it always 1 survived the 28 ported tests). `later-stats.sh` has
  112 cases. `print_stats`'s JSON branch is a `STUB` in `Core/Main.lean` (P11.8b).

### P11.8b `[x]` JSON
- Depends on: P11.8a, P11.7 (`r1095_crlf_empty_match` and the `-U` cases)
- Flag: `--json`.
- Rust: `printer/src/json.rs` (all but `pretty`); `printer/src/jsont.rs` (all);
  `printer/src/util.rs:390-404` (`Serialize` for `NiceDuration`); `printer/src/stats.rs`
  (`Serialize` for `Stats`); `core/main.rs` `print_stats`'s JSON branch (`:441-459`);
  `core/flags/hiargs.rs` `printer` and `printer_json` (`:561-605`); `core/search.rs`
  `Printer::JSON` (`:203`).
- Lean:
  - `Printer/Jsont.lean` (new): the four messages, `SubMatch`, `Data` (`text` when the bytes
    are UTF-8, else `bytes` in base64; a path is always text, D-008), `base64_standard`, and
    a writer of JSON strings with serde_json's escapes (D-025): `\"`, `\\`, `\b`, `\t`,
    `\n`, `\f`, `\r`, and `\u00xx` with lower-case hex for every other byte below 0x20;
    DEL, `/` and non-ASCII are written as they are. Fields in the order of Rust's
    `serialize_field` calls, `null` for `None`, `replacement` only when there is one.
  - `Printer/Json.lean` (new): `JSONConfig` (`always_begin_end`, `replacement`; no
    `pretty`: rg always passes `false`, `hiargs.rs:600`), `JSON`, `JSONSink` with
    `record_matches` (it drops an empty match at the end of the bytes), `replace`,
    `write_begin_message`, the `Sink` instance (no `context_break`: the JSON printer prints
    none), `SubMatches`. The sink's statistics as P11.8a's.
  - `Printer/Api.lean`, `Printer.lean`: `json` in `Api` (PR-4).
  - `Core/Search.lean`: `Printer.json`, whose `SearchResult.stats` is always `some`, as
    Rust's. `Core/Flags/HiArgs.lean`: `printerJson`; the `STUB` goes. `Core/Flags/Defs.lean`:
    `json` supported.
  - `Core/Main.lean`: `print_stats`'s JSON branch. `serde_json::json!` builds a map with
    sorted keys at every level, unlike the printer's messages (seen on rg 15.2.0 in session
    96), so the line is
    `{"data":{"elapsed_total":{"human":…,"nanos":…,"secs":…},"stats":{"bytes_printed":…,`
    `"bytes_searched":…,"elapsed":{"human":…,"nanos":…,"secs":…},"matched_lines":…,`
    `"matches":…,"searches":…,"searches_with_match":…}},"type":"summary"}` with no spaces.
- Tests:
  - `lake test -- printer-json` (new suite): the 6 tests of `json.rs` (`binary_detection`,
    `max_matches`, `max_matches_after_context`, `no_match`, `always_begin_end_no_match`,
    `missing_crlf`), `base64_basic` of `jsont.rs`, and the escape of each byte 0x00 to 0x7F
    against serde_json's table.
  - `flags`: `test_json`.
  - `testdata/diff/later-json.sh`, every case through `t_timed`: one file, several files,
    stdin (path `<stdin>`), no match (only the summary), `-N` (`"line_number":null`),
    `-C1`, `-v -C1` (only then do context lines carry submatches), `--passthru`, `-m1 -A2`,
    `-r` (with `$1`, and with an empty replacement), `--crlf`, `--null-data` (`\u0000` in
    the lines), `-U` with matches over several lines, `a*` (empty matches), invalid UTF-8
    in a line and in a match (base64 with 0, 1 and 2 bytes left over), a line with a tab,
    `\x01`, `\x1f`, `"`, `\`, DEL and `é`, a binary file (`binary_offset`), `-a`,
    `--json -q --stats`, `--json -c` and `-c --json` (the last mode wins), `--json` with
    `--color always`, `-o`, `--heading` (all ignored), `--json --files`.
  - rgtests, 7: `rgtest-json.sh` (new) with `basic`, `replacement`, `quiet_stats`,
    `notutf8_file`, `crlf`, `r1095_missing_crlf`, `r1095_crlf_empty_match`. Not ported:
    `notutf8` (a file name that is not UTF-8, P11.15) and
    `r1412_look_behind_match_missing` (PCRE2 only).
- Done when: `later-json.sh` prints `0 failed` with at least 30 cases; the 7 rgtests print
  `0 failed`; `printer-json` and `flags` pass the tests above; no `STUB` names P11.8 or
  P11.8b.
- Note (session 101): done as written, with these differences. `JSONConfig` is in
  `Printer/Api.lean` with the other two configurations, and `Api` took the type parameters
  `JSON` and `JSONSink` (PR-4 had announced `json` in `Api`). The `Serialize` impls of
  `NiceDuration` and `Stats` are in `Jsont.lean`, with a second, sorted-key form of each for
  `print_stats`, because `Util` and `Stats` cannot import the writer. `Data.text` holds
  bytes, not a `String` (no copy to validate). `printer-json` has 180 checks: the 6 tests, the
  RFC vectors, one check per byte 0x00 to 0x7F against serde_json's table, `Data` for the
  sequences `from_utf8` rejects, the text of every message, and the statistics. `later-json.sh`
  has 100 cases and `rgtest-json.sh` 9 commands from the 7 tests. Rust's pop of an empty match
  at the end of `record_matches` cannot fire (PROGRESS.md session 101). With `--json`, D-022
  shows in `submatches` and in `matches`: a row in TESTING.md "Known divergences".

### P11.9 to P11.13: walker, filter, input, configuration and diagnostic flags

Specified in session 102 at the user's request (DECISIONS.md A-16), from the reference and from
rg 15.2.0; D-027 records what was read and seen, and why each choice below was made. They
replace five one-line tasks of session 0. P11.9 and P11.11 are two tasks each (rule 7, and so
that more of the work can run in parallel worktrees): P11.9a and P11.9b, P11.11a and P11.11b.
"Parallelism" at the end of this section says which tasks may run at the same time and how to
merge them.

What session 102 found already ported, so these tasks do not redo it:

- The walker has every option these flags set: `followLinks` with the loop check by
  `realPath` (D-014), `maxFilesize`, `sortByFileName`, `ignoreFiles` (`add_ignore`),
  `skipStdout`, and the `IgnoreOptions` `gitGlobal`, `gitExclude`, `requireGit`,
  `ignoreCaseInsensitive` (P8.5; `Leangrep/Walkdir.lean`, `Leangrep/Ignore/IO/Walk.lean`).
  The four `walk.rs` tests the old P11.9 line named (`max_filesize`, `symlinks`,
  `first_path_not_symlink`, `symlink_loop`) already pass in suite `walk` (P8.5 note).
- `HiArgs` already reads every field of these flags: `walkBuilder` (`hiargs.rs:874-919`),
  `types` (`:1186`), `globs` (`:1210`, with `--iglob` and `--glob-case-insensitive`),
  `stdout` (`:831`, line or block buffering), `Paths.fromLowArgs` (stdin already consumed).
  `Core/Main.lean` has `types` (`--type-list`'s mode); `Core/Messages.lean` has `message!`,
  `err_message!`, `ignore_message!`, and `setLogLevels` sets the two message flags.
- `LowArgs` has every field (`follow`, `maxFilesize`, `sort`, `iglobs`, `typeChanges`,
  `ignoreFile`, `logging`, `buffer`, `noConfig`, ...). `-f`'s `update` is ported (P9.3), and
  `Cli/Human.lean` parses sizes (P11.5).
- So most of these tasks are each flag's `update` as `defs.rs` writes it, `supported := true`,
  the `defs.rs` tests, and the case files. The new code is: sorting haystacks and
  `SortMode::supported` (P11.9a), `pattern.rs` (P11.11a), `config.rs` and `parse_low`'s
  configuration step (P11.11b), `logger.rs`, the log lines and the flag-name suggestions
  (P11.12).

Rust paths in these tasks are under `reference/ripgrep/crates/` unless they name a crate.
Every task also: removes its `STUB` markers (the comments in the code still say P11.9 and
P11.11; PROGRESS.md "Stubs" maps each to its new task) and its row of PROGRESS.md "Stubs"; adds each flag
it ports to `laterLongNames` in `Tests/Flags.lean` (its names on one new line of their own,
just before the closing `]`, with a comment naming the task); keeps every case file that passed
before passing. Every "seen on rg" below was run in session 102 the way `scripts/difftest.sh`
runs a case (`env -i`, empty `HOME`, `-j1 --no-mmap`, stdin `/dev/null` unless stated).

### P11.9a `[x]` Walker options: `-L`, `--max-filesize`, `--sort`, `--sortr`, `--sort-files`
- Depends on: P9.5 (done). Nothing else: the walker options exist (P8.5).
- Flags: `-L/--follow` (`--no-follow`), `--max-filesize`, `--sort`, `--sortr`, `--sort-files`
  (`--no-sort-files`).
- Rust: `core/flags/defs.rs`: `Follow` (`:2343`, test `:2380`), `MaxFilesize` (`:4008`, test
  `:4045`), `SortFiles` (`:6215`, test `:6255`), `Sort` (`:6303`, test `:6377`), `Sortr`
  (`:6404`, test `:6479`); `core/flags/lowargs.rs` `SortMode::supported` (`:674-709`);
  `core/flags/hiargs.rs` `from_low_args` (`:121-123`, the `supported()` check before
  anything else) and `sort` (`:750-815`); `core/main.rs` `search` (`:107-151`) and `files`
  (`:235-261`), which pass the walk through `args.sort(...)`. Read, already ported:
  `hiargs.rs` `walk_builder` (`:874-919`), `ignore/src/walk.rs` `skip_entry` (`:1095`: roots
  are never skipped) and `skip_filesize` (`:1986`).
- Lean:
  - `Core/Flags/Defs.lean`: the five updates as Rust writes them. `--sort` and `--sortr` take
    `none`, `path`, `modified`, `accessed`, `created`, else the error
    `choice '{unk}' is unrecognized`; `none` clears `sort`; `--sortr` sets `reverse`.
    `--sort-files` sets `{ reverse := false, kind := .path }`, its negation clears `sort`.
    `--max-filesize` parses through `convert.humanReadableU64`. `supported := true` for the
    five; the `STUB` markers go. Do not edit the header's count of `STUB` updates (P11.13
    does; see "Parallelism").
  - `Core/Flags/LowArgs.lean`: `SortMode.supported : SortMode → IO (Except String Unit)`.
    `path`: ok. `modified`, `accessed`: read the metadata of `IO.appPath`, as Rust reads
    `current_exe()`'s; an error gives Rust's text (`sorting by last modified isn't supported:
    {err}`). `created`: always `sorting by creation time isn't supported: ...`, since
    `IO.FS.Metadata` has no creation time; this is Rust's own branch for a system without one
    (D-027). The header's "Not yet ported" line goes.
  - `Core/Flags/HiArgs.lean`: in `fromLowArgs`, `sort.supported` first, where Rust has it.
    `HiArgs.sort` as Rust's: no sort, or `path` ascending, leaves the walk as it is (the
    walker sorts each directory's entries); any other mode collects every haystack first (so
    every walk error is printed before the first search), then sorts:
    - `path` descending: Rust's `h1.path().cmp(h2.path()).reverse()`, where `Path::cmp`
      compares the sequences of components, not the bytes: components split on `/`, repeated
      `/` and every `.` but a leading one dropped, `RootDir < CurDir < ParentDir < Normal`,
      `Normal` components compared as bytes. Seen on rg: `--sortr path` prints `b/c`, `a+`,
      `a/b`, `Z` (component order; byte order would put `a/b` before `a+`). Write the
      comparison as a pure function and test it (below).
    - `modified`, `accessed`: the time from `System.FilePath.metadata` of `haystack.path`
      (follows links, as Rust's `Path::metadata`); `IO.FS.SystemTime` compares seconds then
      nanoseconds. A haystack whose metadata cannot be read (stdin, path `<stdin>`) comes after
      every other in ascending order and before in descending (Rust reverses the whole
      ordering). Seen: `--sort modified hit - Z` prints `Z:hit` then `<stdin>:hit`, `--sortr`
      the reverse.
    - Rust's `sort_by` is stable, so equal times keep the walk's order in both directions. Use
      a stable sort (`List.mergeSort`, as `Walkdir.lean`'s `push` does), not `Array.qsort`.
    - `created` never reaches `sort`: `supported` rejected it.
    The header's "Waiting for later-tier tasks" bullet loses its P11.9 half.
  - `Core/Main.lean`: `search` and `files` go through `sort` as Rust's do; the header's
    `sort` bullet goes.
- Facts seen on rg 15.2.0 (session 102; D-027):
  - `-L` reports a loop (`File system loop found: ...`), a self link (`Too many levels of
    symbolic links`) and a dangling link as errors and exits 2, after printing every match;
    `--no-messages` hides them, the exit code stays 2. Only symbolic links are checked against
    the open directories (walkdir's `follow`), so with `alink -> a/b` and
    `a/b/c/loop -> ../..`, rg prints `alink/c/loop/b/c/f` before it reports the loop at
    `alink/c/loop/b/c/loop`.
  - `--max-filesize N` skips walked files larger than N bytes; a file of exactly N is kept;
    an explicit path is searched whatever its size (`skip_entry` never skips a root).
    `45k`, `''`, `1T`: exit 2 (`invalid format for size`).
  - `--sort path` with several explicit roots keeps them in the order given (`--sort path hit
    b a` prints `b/c` before `a/b`); inside a directory the walker sorts names bytewise
    (`Z` before `a`, and `a/b` before `a+`, since `a` is listed before `a+`).
  - `--sort created` sorts on tmpfs (statx gives a birth time); the port exits 2 (D-027).
  - `/tmp` is mounted `noatime` here, so atimes do not move when rg reads a file. On a
    `relatime` mount they do, unless the atime is later than the file's mtime and ctime and
    less than a day old. The harness runs both binaries in the same directory one after the
    other, so a case that sorts by access time sets each atime explicitly to a distinct date
    in the future (`touch -a -d 2099-01-0N FILE`), which no read moves.
- Tests:
  - `lake test -- flags`: `test_follow`, `test_max_filesize`, `test_sort`, `test_sortr`,
    `test_sort_files`; the five names in `laterLongNames`. `unsupported_rejected`'s
    "accepted" loop gives every flag that takes a value the value `1`, which `--sort` and
    `--sortr` reject: give them `path`.
  - `lake test -- flags-hiargs`: the path comparison (`a+` against `a/b` both ways, `./b`
    against `a`, `a//b` equal to `a/b`, `a/./b` equal to `a/b`, a leading `/`, a byte above
    0x7F), and `SortMode.supported` (ok for `path`, `modified`, `accessed`; the error for
    `created`).
  - `testdata/diff/later-walk.sh` (new), with the one case of `later.sh` (`--files -L` on the
    fixture tree); `later.sh` is then empty and is deleted. Cases:
    - `-L`: the fixture tree (`link-to-readme`, `link-to-src`, the loop `src/deep/loop`) with
      `--files`, a search and `-c`; `-L --no-follow` and `--no-follow -L`; a scratch tree with
      a link to an ancestor, a self link, a dangling link, the two-level loop above, a link
      to a file; an explicit path that is a link to a directory, with and without `-L`;
      `-L --no-messages`; `-L -q`; `-L --max-filesize`.
    - `--max-filesize`: `0`, a file's exact size and one less, `1K`, `2K`, `1M`, with
      `--files` and with a search, an explicit file larger than the limit, a directory given
      explicitly, a later value overriding an earlier one, and the invalid values `45k`, `''`,
      `1T`, `44444444444444444444`, `34359738368G` (exit 2).
    - `--sort path` over nested directories with `a+` beside `a/`, upper-case names, several
      explicit roots, with `--files`, `-l`, `-c`, `--count-matches`, `-n`, `--heading`, `-L`.
      `--sortr path` over the same tree. `--sort-files`, `--no-sort-files` after it,
      `--sort none`, `--sortr none --sort path`, `--sort created --sort-files`,
      `--sort-files --sortr path`; `--sort bogus` (exit 2).
    - `--sort modified` and `--sortr modified` with times set by `touch -m -d`: distinct
      times, two equal times (walk order kept in both directions), stdin among the paths
      (`t_stdin`), `--files`.
    - `--sort accessed` and `--sortr accessed` with future atimes, as above.
    - No case uses `--sort created` (D-027; TESTING.md row instead).
  - rgtests, 19, each in the case file of its Rust source at its source position:
    `rgtest-misc.sh`: `max_filesize_parse_error_length`, `max_filesize_parse_error_suffix`,
    `max_filesize_parse_no_suffix`, `max_filesize_parse_k_suffix`,
    `max_filesize_parse_m_suffix`, `max_filesize_suffix_overflow`, `symlink_follow`,
    `sort_files`, `sort_accessed`, `sortr_accessed` (10); `rgtest-feature.sh`:
    `f263_sort_files`, `f263_sort_files_reverse`, `f2361_sort_nested_files` (3);
    `rgtest-regression.sh`: `r391`, `r693_context_in_contextless_mode`,
    `r1389_bad_symlinks_no_biscuit`, `r1446_respect_excludes_in_worktree`, `r2198` (5);
    `rgtest-binary.sh`: `matching_files_inconsistent_with_count`, all its commands (1). The
    sleeps of `sort_setup` (`misc.rs:1155`) and `f2361` become `sleep 0.1` and `sleep 0.2`;
    `sort_accessed` and `sortr_accessed`, which read the files they sort, also set their
    atimes as above (say so in a comment: a deviation from the Rust setup, for the harness);
    `f2361_sort_nested_files` lists files without reading them and stays as Rust's.
    `dir.create_size` is `truncate -s`. The 150,000-line file of
    `matching_files_inconsistent_with_count` is written with a bash loop or `yes | head`.
  - TESTING.md "Known divergences": a row for `--sort created --files` (rg: sorted by birth
    time, exit 0; leangrep: nothing, exit 2), run as the table says.
- Done when: `later-walk.sh` prints `0 failed` with at least 45 cases; the 19 rgtests print
  `0 failed`; `flags` and `flags-hiargs` pass the tests above; `scripts/difftest.sh` over all
  files prints `0 failed` (the `later.sh` failure is gone with the file); the TESTING.md row
  exists; the P11.9 `STUB` row of PROGRESS.md is gone.
- Note (session 105, run in a parallel worktree, A-16): `later-walk.sh` has 179 cases. The
  plan's `-L --no-messages` case is not in it: the flag is P11.11b's, which this worktree does
  not have; it stays in P11.13's `later-sweep.sh`, where it is already listed, and a comment in
  `later-walk.sh` says so. `HiArgs.sort` is `sortHaystacks` (a structure field is called
  `sort`), with `sortCollects` and the pure `pathCmp`; `Core/Main.lean` gets a `Haystacks` value
  that `next` steps, where Rust has an iterator. All 19 rgtests are ported at their source
  positions (24 commands: `misc.rs` 10, `feature.rs` 4, `regression.rs` 6, `binary.rs` 4).

### P11.9b `[x]` walkdir's own tests
- Depends on: P8.5 (done). It tests `Leangrep/Walkdir.lean` directly, so it needs nothing of
  P11.9a and may run beside it.
- Rust: `walkdir-2.5.0/src/tests/recursive.rs` (48 tests), `src/tests/util.rs` (`Dir`:
  `tmp`, `mkdirp`, `touch`, `symlink_file`, `symlink_dir`, `run_recursive`;
  `RecursiveResults`: `ents`, `errs`, `paths`, `sorted_paths`, `sorted_ents`,
  `assert_no_errors`).
- Lean: `Tests/Walkdir.lean` (new), suite `walkdir`, registered in `Tests/Main.lean`. Helpers
  as `util.rs`'s, over a temporary directory (as `Tests/Walk.lean`'s `withTmp`), driving
  `Walkdir.WalkDir` and `IntoIter.next` / `skipCurrentDir`. Port these 37 tests under Rust's
  names, in Rust's order: `empty`, `empty_follow`, `empty_file`, `empty_file_follow`,
  `one_dir`, `one_file`, `one_dir_one_file`, `many_files`, `many_dirs`, `many_mixed`,
  `nested`, `siblings`, `sym_root_file_nofollow`, `sym_root_file_follow`,
  `broken_sym_root_dir_root_is_always_followed`, `sym_root_dir_nofollow_root_follow`,
  `sym_root_dir_follow`, `sym_file_nofollow`, `sym_file_follow`, `sym_dir_nofollow`,
  `sym_dir_follow`, `sym_noloop`, `sym_loop_detect`, `sym_self_loop_no_error`,
  `sym_file_self_loop_io_error`, `sym_dir_self_loop_io_error`, `min_depth_1`, `min_depth_2`,
  `max_depth_0`, `max_depth_1`, `max_depth_2`, `min_max_depth_diff_nada`,
  `min_max_depth_diff_0`, `min_max_depth_diff_1`, `skip_current_dir`, `sort_by_file_name`,
  `regression_skip_current_dir` (without its `max_open(1)`: it checks that two
  `skip_current_dir` calls in a row are harmless).
  - Leave out each `metadata()` assertion (`DirEntry::metadata` is not ported) and say so in
    the suite's header; keep every other assertion.
  - Not ported, 11, listed in the header with the reason: `send_sync_traits` (Rust traits);
    `nested_small_max_open`, `sort_max_open` (`max_open`: the Lean walker reads a directory
    whole); `contents_first`; `same_file_system` (D-014); `filter_entry` (`FilterEntry`);
    `sort_by`, `sort_by_key` (only `sort_by_file_name` is ported);
    `broken_sym_root_dir_nofollow_and_root_nofollow`,
    `broken_sym_root_dir_follow_and_root_nofollow`, `sym_root_dir_nofollow_root_nofollow`
    (`follow_root_links(false)`: always on in the port).
- If a test fails, the walker is wrong (CLAUDE.md): fix `Walkdir.lean` (a fix to its
  internals) and log it. P11.9a does not edit `Walkdir.lean`.
- Note: `lake test -- walk` now runs `walk` and `walkdir` (the prefix matches both).
- Done when: `lake test -- walkdir` passes with 0 failed, 0 skipped and at least 150 checks
  (the 37 tests hold 195 assertions besides the `metadata()` ones), the 37 tests by name;
  PORT_MAP.md's `walkdir-2.5.0/src/tests/` row is `done`.
- Note (session 106): done as written; every test passed on the first run, so
  `Walkdir.lean` is unchanged. `walkdir` has 201 checks: one per Rust assertion of the 37
  tests (197, counting `broken_sym_root_dir_root_is_always_followed`'s two assertions once
  per `follow_links` value, which the 195 above did not), 3 more in
  `regression_skip_current_dir` (Rust's test asserts nothing: they check that the walk
  goes on after the two skips and that a third skip on a finished walk changes nothing), and
  one that the list holds 37 tests. `sorted_ents` orders by `Path::cmp`, component by
  component (`d/a/zzz` before `d/a-link`), not by bytes: `sym_dir_nofollow` and
  `sym_dir_follow` depend on it (a byte sort fails 15 checks in them). `read_link` runs
  `readlink` (Lean has no call). Checked by mutation, then reverted: no loop check fails
  5 checks of `sym_loop_detect`; `skipCurrentDir` doing nothing fails `skip_current_dir`; a
  root link not descended fails 5 in two tests. (`regression_skip_current_dir` cannot tell a
  skip that does nothing from a real one: on its tree the entries left are the same.) The
  suite's `Tests/Main.lean` lines follow `walk`'s, not the end of the lists (the last
  suite line has no comma to add, which every parallel task would conflict on).

### P11.10 `[x]` Filter options
- Depends on: P9.5 (done).
- Flags: `--iglob`, `--glob-case-insensitive` (`--no-glob-case-insensitive`), `--type-add`,
  `--type-clear`, `--type-list`, `--ignore-file`, `--ignore-file-case-insensitive`
  (`--no-ignore-file-case-insensitive`), `--no-ignore-files` (`--ignore-files`),
  `--no-ignore-global` (`--ignore-global`), `--no-ignore-exclude` (`--ignore-exclude`),
  `--no-require-git` (`--require-git`).
- Rust: `core/flags/defs.rs`: `GlobCaseInsensitive` (`:2596`, test `:2627`), `IGlob`
  (`:3093`, `:3129`), `IgnoreFile` (`:3211`, `:3255`), `IgnoreFileCaseInsensitive` (`:3274`,
  `:3306`), `NoIgnoreExclude` (`:4444`, `:4475`), `NoIgnoreFiles` (`:4491`, `:4522`),
  `NoIgnoreGlobal` (`:4537`, `:4569`), `NoRequireGit` (`:4834`, `:4873`), `TypeAdd` (`:6940`,
  `:7003`), `TypeClear` (`:7027`, `:7064`), `TypeList` (`:7169`, `:7200`). Read, already
  ported, to be checked and not rewritten: `hiargs.rs` `types` (`:1186`), `globs` (`:1210`),
  `walk_builder` (`:874-919`); `main.rs` `types` (`:329-348`); `ignore/src/walk.rs`
  `add_ignore` (`:745-766`); `ignore/src/types.rs` `definitions` (`:367-376`), `clear`
  (`:407`), `add_def` (`:442`).
- Lean:
  - `Core/Flags/Defs.lean`: the eleven updates as Rust writes them (`--type-list` sets
    `mode := args.mode.update .types`; `--type-add`, `--type-clear` push `TypeChange.add`,
    `.clear`; `--iglob` pushes onto `iglobs`; `--ignore-file` onto `ignoreFile`; the switches
    set their `Bool`); `supported := true`; the `STUB` markers go.
  - Nothing else is expected to change (session 102 read the modules listed above). If a case
    shows otherwise, fix the module's internals (rule 4) and log it.
- Facts seen on rg 15.2.0 (session 102; D-027):
  - `--ignore-file-case-insensitive` applies to `.gitignore`, `.ignore`, `.rgignore` and the
    global gitignore, not to `--ignore-file` files: `add_ignore` builds its matcher with a
    plain `GitignoreBuilder::new(cwd)` (`walk.rs:754`). Seen: an `--ignore-file` holding `SUB`
    leaves `sub/d.txt` in with the flag, while `.gitignore`'s `myfile` drops `MYFILE`.
  - `--no-ignore` does not turn `--ignore-file` off; `--no-ignore-files` does.
  - A missing `--ignore-file`: a message on stderr (`ignore_message!`), exit 0 when something
    matched.
  - `--type-add foo`, `--type-add ':*.x'`, `--type-add 'a b:*.x'`,
    `--type-add 'foo:include:nope'`: `invalid definition ...`, exit 2.
    `--type-clear md -t md`: `unrecognized file type: md`, exit 2. `--type-clear nope` is no
    error. `-t foo --type-add 'foo:*.x'` works in either order (selections are checked when
    the matcher is built). `--type-add 'rust:*.x'` adds to the existing type.
  - `--type-list` lists the definitions sorted by name, each with its globs sorted:
    `--type-add 'zz:*.zz' --type-add 'zz:*.aa' --type-add 'zz:*.bb'` lists
    `zz: *.aa, *.bb, *.zz`.
  - `--glob-case-insensitive` makes every `-g` glob case-insensitive, before or after it;
    `--iglob` globs always are.
- Tests:
  - `lake test -- flags`: `test_glob_case_insensitive`, `test_iglob`, `test_ignore_file`,
    `test_ignore_file_case_insensitive`, `test_no_ignore_exclude`, `test_no_ignore_files`,
    `test_no_ignore_global`, `test_no_require_git`, `test_type_add`, `test_type_clear`,
    `test_type_list`; the eleven names in `laterLongNames`.
  - `testdata/diff/later-filter.sh` (new). Cases:
    - `--iglob`: alone, negated (`!*.HTML`), with `-g` before and after it, a directory glob,
      `--files`.
    - `--glob-case-insensitive` before and after `-g`; `--no-glob-case-insensitive` after it.
    - `--type-add`: a new type with `-t` and with `-T`, two globs for one type, `include:`
      (`combo:include:wat,py`), adding to a default type, `-t` before `--type-add`, the four
      invalid definitions above (exit 2).
    - `--type-clear`: a default type then `-t` it (exit 2), cleared then added again, an
      unknown name, with `--type-list`.
    - `--type-list`: alone, after `--type-add` (several globs, unsorted) and `--type-clear`,
      with a pattern and a path given.
    - `--ignore-file`: one file, two (the later one wins: `f45_precedence_internal`), a
      relative path from another directory (`t_in`), a missing file, a directory (`r228`),
      re-included by `.ignore` (`f45_precedence_with_others`), with `--no-ignore`,
      `--no-ignore-files` and `--ignore-files` after it.
    - `--ignore-file-case-insensitive`: `.gitignore` (`r1164`), `.ignore`, `.rgignore`, the
      global gitignore (found through `t_env XDG_CONFIG_HOME=...`, as `core-walk.sh` does), and
      an `--ignore-file` (unaffected); its negation after it.
    - `--no-ignore-global`: the global gitignore through `HOME` and through
      `XDG_CONFIG_HOME`; `--ignore-global` after it; with `--no-ignore-vcs`.
    - `--no-ignore-exclude`: `.git/info/exclude` in a directory with `.git/`;
      `--ignore-exclude` after it; with `--no-ignore-vcs`.
    - `--no-require-git`: a `.gitignore` in a `scratch` directory (no `.git`), nested
      directories, `--require-git` after it.
  - rgtests, 12, each in the case file of its Rust source at its source position:
    `rgtest-misc.sh`: `file_type_clear`, `file_type_add`, `file_type_add_compose`,
    `glob_case_insensitive`, `glob_always_case_insensitive`, `type_list` (6);
    `rgtest-feature.sh`: `f45_relative_cwd`, `f45_precedence_with_others`,
    `f45_precedence_internal` (3); `rgtest-regression.sh`: `r228`, `r1164`,
    `r3179_global_gitignore_cwd` (3; its paths are absolute and canonical:
    `t_in a/b/c --files --ignore-file "$(realpath "$dir")/.test.gitignore" "$(realpath "$dir")"`).
    The four `feature.rs` tests that also need `--sort` wait for P11.13.
- Done when: `later-filter.sh` prints `0 failed` with at least 45 cases; the 12 rgtests print
  `0 failed`; `flags` passes the eleven tests; the P11.10 `STUB` row of PROGRESS.md is gone.
- Note (session 107, in a parallel worktree): done as written; no module but `Defs.lean` and the
  test files changed, as the plan expected (every case passed at its first run but for one
  that used P11.11b's `--no-messages`, which was left out). `later-filter.sh` has 115 cases
  and the 12 rgtests are 15 commands. `--iglob` with a bare directory name (`--iglob dir`,
  `DIR/`) whitelists the directory and no file in it: rg exits 2 ("No files were searched"),
  as the port does; the case file also has `DIR/**`, which does select the files. One fix in
  `Tests/Flags.lean`: `helpNames` read `--ignore-file` out of the description of
  `--no-ignore-files` ("Don't use --ignore-file arguments.") and counted it as a listed flag;
  it now reads the flag column only (a test helper, no check weakened).

### P11.11a `[x]` `-f/--file`: patterns from files and stdin
- Depends on: P9.5 (done).
- Flag: `-f/--file`. Its `update` is ported (P9.3); the flag is still rejected.
- Rust: `cli/src/pattern.rs` (all): `InvalidPatternError` (`:12`, `Display` `:27`),
  `pattern_from_bytes` (`:67`), `patterns_from_path` (`:82`), `patterns_from_stdin`
  (`:104`), `patterns_from_reader` (`:141`), tests `bytes` (`:165`) and `os` (`:173`);
  `bstr-1.13.0/src/io.rs` `for_byte_line` (`:139`) and `trim_line_slice` (`:421-429`): lines
  end at `\n`, a `\r` before it goes too, a last line without `\n` counts, an empty input
  has no line; `core/flags/hiargs.rs` `Patterns::from_low_args` (`:980`), its
  `PatternSource::File` branch; `core/flags/defs.rs` `File` (`:1989`, test `:2037`).
- Lean:
  - `Leangrep/Cli/Pattern.lean` (new; import it in `Leangrep.lean`): `InvalidPatternError`
    (`original`, `validUpTo`) with Rust's `Display` text, `original` escaped with
    `Cli.escape`; `patternFromBytes`; `patternsFromReader` as a pure function over the bytes
    read, splitting with `Bstr.ByteSlice.lines` (the same lines as `for_byte_line`) and
    stopping at the first line that is not UTF-8 with Rust's `"{line_number}: {err}"`;
    `patternsFromPath` (Rust's `"{path}: {err}"` when the file cannot be opened,
    `"{path}:{err}"`, no space, when reading or decoding fails) and `patternsFromStdin`
    (`"<stdin>:{err}"`), which read the whole input. Not ported: `pattern_from_os` (arguments
    are `String`, D-008). Error text is not compared (D-015); keep Rust's anyway.
  - `Core/Flags/HiArgs.lean`: the `.file` branch of `Patterns.fromLowArgs` as Rust's: `-`
    reads stdin once and sets `stdinConsumed` (a second `-f -` is the error
    `error reading -f/--file from stdin: stdin has already been consumed`); any other path
    goes through `patternsFromPath`; every pattern joins the `-e` ones in command-line order
    and is deduplicated. The `STUB`, its PROGRESS.md row and the header's `-f` half of the
    "Waiting for later-tier tasks" bullet go. `Paths.fromLowArgs` already refuses `-` after
    stdin was consumed and searches `./` when no path is given.
  - `Core/Flags/Defs.lean`: `file`: `supported := true` (its doc comment no longer says it is
    rejected).
- Facts seen on rg 15.2.0 (session 102; D-027):
  - An empty pattern file gives no pattern: nothing can match, rg searches nothing and exits 1
    (`matches_possible`); with `-v` every line is printed. An empty line is the empty pattern,
    which matches every line.
  - CRLF lines work (the `\r` is stripped). A last line without `\n` is a pattern (`r1259`).
  - A line that is not UTF-8: exit 2 (`bad:2: found invalid UTF-8 in pattern at byte offset 2:
    ...`). A missing file: exit 2. A directory: exit 2 (`d:Is a directory (os error 21)`).
  - `-f -` with no path searches `./` (stdin is used up); `-f - -` and `-f - -f -`: exit 2.
- Tests:
  - `lake test -- cli-pattern` (new suite, `Tests/CliPattern.lean`): `bytes` (`os` is not
    ported, D-008); the cases of bstr's `lines_without_terminator` (`io.rs:477`) run through
    `patternsFromReader`; an invalid line's error (line number, `validUpTo`, text).
  - `lake test -- flags`: `test_file` without its `#[cfg(unix)]` block (arguments that are
    not UTF-8, D-008); `file` in `laterLongNames`. `unsupported_rejected` uses `-f` and
    `--no-config` as its example of rejected flags: replace that line with exactly
    `  parsesTo n ["-i", "--pre=x", "-n", "-z"] (·.unsupported) #["--pre", "-z"]`
    (P11.11b writes the same line, so the two merge cleanly).
  - `testdata/diff/later-patterns.sh` (new). Cases: `-f FILE`, `-fFILE`, `--file=FILE`, two
    `-f`, `-f` with `-e` in both orders and with a pattern repeated (deduplicated), an empty
    file (exit 1) and with `-v`, a file of one empty line and with `-v`, CRLF lines, a last
    line without `\n`, `-F -f` with metacharacters, `-x -f`, `-w -f`, `-i -f`, `-o`, `-c`,
    `-l`, `--count-matches`, `-r` with several patterns; `-f -` with a path (`t_stdin`), and
    without one (the stdin file under a hidden name, so the search of `./` does not list it),
    `-f - -`, `-f - -f -`; a missing file, a directory, a line that is not UTF-8, a pattern
    that does not compile (each exit 2).
  - rgtests, 8 and one command, each at its source position: `rgtest-feature.sh`: `f7`,
    `f7_stdin` (`t_stdin`), and `f740_passthru`'s `-f` command (its comment goes);
    `rgtest-regression.sh`: `r900`, `r1176_literal_file`, `r1176_line_regex`,
    `r1259_drop_last_byte_nonl`, `r1334_invert_empty_patterns` (four commands),
    `r1334_crazy_literals`.
  - The size measurement P14.2 asked for (PROGRESS.md session 82; D-026): with a pattern file
    of N distinct literals of 9 to 13 bytes, N = 10,000, 50,000, 100,000 and 200,000, run
    `-F -f` and `-f` with both binaries; record exit codes and times in PROGRESS.md. Where rg
    searches and leangrep stops at the size limit, add a TESTING.md "Known divergences" row
    with the smallest such N (D-026). A run of leangrep over a minute is a "Performance notes"
    entry. No case file holds such a file.
- Done when: `later-patterns.sh` prints `0 failed` with at least 30 cases; the 8 rgtests and
  the `f740_passthru` command print `0 failed`; `cli-pattern` and `flags` pass the tests above;
  PROGRESS.md has the measurement; the `-f` `STUB` row of PROGRESS.md is gone.
- Note (session 108): done as written, with these differences. `patternsFromPath` and
  `patternsFromStdin` return `IO (Except String (Array String))` (the error is the message
  Rust's `io::Error` carries). `cli-pattern` has 53 checks: `bytes`, the 14 cases of
  `lines_without_terminator`, the errors of a line that is not UTF-8, and, beyond the plan,
  `patternsFromPath` on real files (the three error prefixes), `patternsFromStdin` on a replaced
  stdin, and the `-f` branch of `Patterns.fromLowArgs` (order, deduplication, `-f -` once, an empty
  file taking no positional argument as pattern); the last is here because `Tests/HiArgs.lean`
  belongs to P11.9a. `later-patterns.sh` has 91 cases. The measurement found no size limit up to
  200,000 literals (PROGRESS.md session 108), so no row in "Known divergences". Deduplication
  cannot be seen in any output, so only the unit test catches its removal.

### P11.11b `[x]` Configuration file, messages and buffering
- Depends on: P9.5 (done).
- Flags: `--no-config`, `--no-messages` (`--messages`), `--no-ignore-messages`
  (`--ignore-messages`), `--line-buffered` (`--no-line-buffered`), `--block-buffered`
  (`--no-block-buffered`); the variable `RIPGREP_CONFIG_PATH`.
- Rust: `core/flags/config.rs` (all): `args` (`:16`), `parse` (`:63`), `parse_reader`
  (`:84`), tests `basic` (`:116`), `error` (Unix `:139`, other systems `:164`);
  `core/flags/parse.rs` `parse_low` (`:64-114`: parse, `set_log_levels`, special mode,
  `--no-config`, the configuration's arguments, parse again over them followed by the command
  line, `set_log_levels` again); `core/flags/defs.rs`: `BlockBuffered` (`:520`, test `:561`),
  `LineBuffered` (`:3539`, `:3584`), `NoConfig` (`:4278`, `:4311`), `NoIgnoreMessages`
  (`:4585`, `:4618`), `NoMessages` (`:4739`, `:4771`). Read, already ported:
  `core/messages.rs` (`Core/Messages.lean`), `HiArgs.stdout` (`hiargs.rs:831`).
- Lean:
  - `Leangrep/Core/Flags/Config.lean` (new; import it in `Leangrep.lean`): `args`
    (`RIPGREP_CONFIG_PATH` unset or empty: no arguments; a file that cannot be read: Rust's
    `message!` and no arguments; each line error: `message!("{path}:{err}")`), `parse`, and
    `parseReader` as a pure function over the file's bytes: `linesWithTerminator`, `trim`,
    skip empty lines and lines starting with `#`. A line that is not UTF-8 cannot be a
    `String` argument (D-008): it becomes the error `"{line_number}: {err}"` and is left out,
    which is Rust's branch for systems whose arguments must be Unicode (`config.rs:164`;
    D-027). Its `log::debug!` lines are P11.12's.
  - `Core/Flags/Parse.lean`: `parseLow` as Rust's `parse_low`, then `checkSupported` on the
    final arguments (not in Rust; P9.3). The header's config sentence and the `ponytail:` line
    go. `setLogLevels` stays as it is (its logging half is P11.12's).
  - `Core/Flags/Defs.lean`: the five updates as Rust writes them (`--no-config` sets
    `noConfig := true`; `--line-buffered` and `--block-buffered` set `buffer` to `.line` or
    `.block`, their negations to `.auto`); `supported := true`; the `STUB` markers go.
- Facts seen on rg 15.2.0 (session 102; D-027), with `t_env RIPGREP_CONFIG_PATH=...`:
  - `#` lines and blank lines are skipped, lines are trimmed (indented lines and CRLF lines
    work), and the file's arguments come before the command line's: `-N` on the command line
    overrides `-n` in the file. `--no-config` on the command line skips the file.
  - A missing file and a directory: a message (`failed to read the file specified in
    RIPGREP_CONFIG_PATH: ...`), then the search goes on (exit 0 when it matches).
    `--no-messages` on the command line hides the message. An empty variable: no message.
  - A pattern in the file is the first positional: `foo` in the file makes `hay` the path.
    `-e bar` in the file makes both command-line words paths.
  - A bad flag value in the file exits 2, as on the command line.
  - `--no-messages` in the file hides later messages (a missing path), exit stays 2.
  - `--help` in the file: rg panics (`hiargs.rs:116`, exit 101); the port exits 2 with an
    error (`HiArgs.fromLowArgs`). A TESTING.md row, no case (D-027).
  - A line that is not UTF-8 (`ab\xffc`): rg keeps it as an argument (here a pattern, so
    `pattern given is not valid UTF-8`, exit 2); the port drops it with a message and goes
    on. A TESTING.md row, no case (D-027).
  - `--no-messages`: an error still exits 2, only its message goes (`err_message!` sets
    `errored` before it looks at the flag).
  - `--no-ignore-messages`: a bad glob in `.ignore` (`{b`) prints
    `./.ignore: line 2: error parsing glob '{b': ...` in both binaries; the flag hides it, so
    does `--no-messages`; `--ignore-messages` after it brings it back.
- Tests:
  - `lake test -- flags-config` (new suite, `Tests/FlagsConfig.lean`): `basic`; `error` as
    Rust's non-Unix version (one error, the arguments `quux` and `baz`), with a comment on
    D-027.
  - `lake test -- flags`: `test_no_config`, `test_no_messages`, `test_no_ignore_messages`,
    `test_line_buffered`, `test_block_buffered`; the five names in `laterLongNames`;
    `unsupported_rejected`'s example line replaced exactly as P11.11a says.
  - `testdata/diff/later-config.sh` (new). Cases: every fact above that has a case; a file
    holding `--line-buffered`, `--block-buffered`, `--no-messages`, `--no-ignore-messages`;
    a bad flag value in the file (`-m` then `x`); `--no-config` given twice; `--no-messages`
    with a missing path, with `-q`, `--messages` after it; `--no-ignore-messages` with a bad
    `.ignore`, and `--ignore-messages` after it; `--line-buffered`, `--block-buffered` in both
    orders and negated, with `t_head 1`. No case uses a flag of P11.9a, P11.10 or P11.11a
    (P11.13 combines them).
  - rgtests, 2: `rgtest-feature.sh`: `f196_persistent_config` (`t_env
    RIPGREP_CONFIG_PATH=.ripgreprc`), `f1404_nothing_searched_ignored`.
  - TESTING.md "Known divergences": the two rows above (`--help` in the file; a line that is
    not UTF-8), run as the table says.
- Done when: `later-config.sh` prints `0 failed` with at least 30 cases; the 2 rgtests print
  `0 failed`; `flags-config` and `flags` pass the tests above; the two TESTING.md rows exist;
  the P11.11 `STUB` row of PROGRESS.md (`blockBuffered`, ...) is gone.
- Note (session 103, a parallel run): done as written, with these differences. `parseLow`
  reads the file with `Config.args` before it parses again; the first `setLogLevels` is what
  lets `--no-messages` on the command line hide the message about a missing file, as in
  Rust. `later-config.sh` has 83 cases. Its `t_head` cases read a 100,000-line file: with a
  few lines the exit code of the writer depends on whether `head` has closed the pipe yet
  (rg exits 1 on a broken pipe before a match is counted). `flags-config` has 18 checks:
  `basic`, `error` and the shapes of PROGRESS.md session 103. The two TESTING.md rows are
  at the end of "Known divergences". The shared files (`Defs.lean`'s header, the shared
  PORT_MAP.md rows) are left to P11.13, as "Parallelism" says.

### P11.12 `[x]` Diagnostics: `--debug`, `--trace`, flag suggestions
- Depends on: P11.11b. Its first log lines are in `Config.lean` and in the configuration step
  of `parseLow`, which P11.11b writes, and both tasks edit `parseLow` and `setLogLevels`.
- Flags: `--debug`, `--trace`.
- Rust: `core/logger.rs` (all); `core/flags/parse.rs`: `set_log_levels` (`:116`, the
  `log::set_max_level` half), the two `log::debug!` of `parse_low` (`:89`, `:97`), the
  `UnrecognizedLong` branch of `Parser::parse` (`:265`), `suggest` (`:404`),
  `find_similar_names` (`:418`), `jaccard_index` (`:454`), `ngrams` (`:466`);
  `core/flags/defs.rs`: `Debug` (`:1458`, test `:1493`), `Trace` (`:6773`, test `:6803`);
  the log lines of the `core` crate: `flags/config.rs:19` and `:47`, `flags/hiargs.rs:175`,
  `:954`, `:1092`, `:1103`, `:1117`, `:1127`, `:1130` (the others in `hiargs.rs` are for PCRE2
  and hyperlinks, skip tier), `haystack.rs:70`, `search.rs:255` (`log::trace!`).
- Lean:
  - `Leangrep/Core/Logger.lean` (new; import it in `Leangrep.lean`): the level as an
    `IO.Ref` (Rust's `log::set_max_level`: warn, debug, trace; warn by default, and nothing in
    the port logs at warn), `debug` and `trace` taking Rust's target, file and line, and a
    pure `format` that writes Rust's `"{LEVEL}|{target}|{file}:{line}: {msg}"`, printed through
    `Messages.eprintlnLocked` (so with `rg: ` first). Seen on rg: `rg: DEBUG|rg::flags::config|
    crates/core/flags/config.rs:19: RIPGREP_CONFIG_PATH environment variable is not set,
    therefore not reading any config file`. Targets and files are Rust's (`rg::flags::hiargs`,
    `crates/core/flags/hiargs.rs`), lines are Rust's line numbers, written as constants.
  - `Core/Flags/Parse.lean`: `setLogLevels` sets the level from `logging`; the two `debug`
    lines of `parseLow`; `suggest`, `findSimilarNames`, `jaccardIndex`, `ngrams` in Rust's
    order, and the "similar flags" text after `unrecognized flag --NAME`. `THRESHOLD` is
    `0.4` against an `f64` quotient of two small counts: compare `5 * intersection ≥
    2 * union` in `Nat`, which gives the same answer (a quotient other than 2/5 is at least
    `1/(5 * union)` away from 0.4, far above `f64` rounding); say so in a comment. The
    header's two "not yet" sentences go.
  - `Core/Flags/Config.lean`, `Core/Flags/HiArgs.lean`, `Core/Haystack.lean`,
    `Core/Search.lean`: the log lines listed above, at Rust's places, with Rust's text.
    `Haystack.lean`'s header sentence on the dropped `log::debug!` goes.
  - `Core/Flags/Defs.lean`: `debug` and `trace` set `logging` (`.debug`, `.trace`);
    `supported := true`; the `STUB` markers go.
  - Not ported (D-027; P11.18 later ported the IO modules' lines): the log lines of every
    other crate (grep-cli's `is_readable_stdin`,
    ignore's walker and gitignore reader, globset, the searcher, the printers, grep-regex,
    regex-automata). The pure core cannot write to stderr (D-005); the IO modules of other
    crates would need a logging facade below `core`, Rust's `log` crate (DECISIONS.md PR-5,
    asked as Q-15; this task does not wait for the answer). stderr text is not compared
    (D-015), and whether stderr is empty is decided by `core`'s lines: every run that gets
    past the special modes logs from `config.rs` or `parse.rs` first.
- Facts seen on rg 15.2.0 (session 102; D-027):
  - `--debug --version` and `--debug -h` write nothing to stderr (the special mode returns
    before anything is logged). `--debug PAT FILE` writes 9 lines, `--trace PAT FILE` 15,
    `--debug --files` 10, `--debug PAT` with no match 9 (exit 1), `--debug 'a(' f` 12 (exit 2),
    `--debug` alone 4 (exit 2). `--debug --sort bogus` writes only the parse error (it comes
    before `set_log_levels`). `--debug --no-messages` still logs.
  - Suggestions (`similar flags that are available: ...` after an empty line): `--colour`:
    `--color`; `--no-ignor`: `--no-ignore, --ignore, --no-ignore-dot, --no-ignore-exclude,
    --no-ignore-files, --no-ignore-global, --no-ignore-parent, --no-ignore-vcs`; `--sortt`:
    `--sort, --sortr`; `--null-dat`: `--null-data`; `--hidde`: `--hidden, --no-hidden`;
    `--type-ad`: `--type, --type-add`; `--context-sep`: `--context, --context-separator,
    --no-context-separator, --field-context-separator`; `--no-file-name`: `--no-filename`.
    None for `--debgu`, `--fles`, `--ab`, `--zzzzzz`, `--line`.
  - `--x` and `--i` are not unrecognised: `FlagMap` keys short names (one byte) and long
    names in one map, so `--x` is `-x`. The port's `FlagMap` does the same.
- Tests:
  - `lake test -- flags-parse` (new suite, `Tests/FlagsParse.lean`): `findSimilarNames` and
    `suggest` for every name above, exactly as rg printed them; `ngrams` of names of 0, 1, 2
    and 3 bytes; `jaccardIndex` at the threshold (2 of 5: similar) and just under it; the
    logger's `format` for both levels.
  - `lake test -- flags`: `test_debug`, `test_trace`; both names in `laterLongNames`.
  - `testdata/diff/later-diagnostics.sh` (new). Only stdout, the exit code and whether stderr
    is empty are compared, so each case checks that `--debug` or `--trace` changes nothing
    else: a search, `-c`, `-l`, `--files`, `-q`, `--json` (`t_timed`), `--no-messages`,
    `--no-config`, no match, a pattern error, a missing path, no pattern, a configuration file
    (`t_env`) and `--debug` inside it, `--debug --version`, `--debug -h`, `--debug --help`,
    `--trace --debug`, `--debug --trace`; unrecognised flags with and without suggestions
    (exit 2), `--x`. Only flags supported once P11.11b is done (P11.13 combines the rest).
- Done when: `later-diagnostics.sh` prints `0 failed` with at least 20 cases; `flags-parse`
  and `flags` pass the tests above; the P11.12 `STUB` row of PROGRESS.md is gone.
- Note (session 104, a parallel run): done as written, with these differences. `Logger.format`
  is Rust's `"{LEVEL}|{target}|{file}:{line}: {msg}"`; `Logger.enabled` lets a caller skip building
  a message (`search.rs:255`'s is built for every haystack otherwise). The `haystack.rs:70` line
  ends with `metadata: not shown`: `DirEntry::metadata` is not ported (`Ignore/IO/Api.lean`), so
  only that stderr text differs from rg's. `later-diagnostics.sh` has 103 cases; the special
  modes (`--version`, `-h`, `--help`: their text is our own, D-015) are cut with `t_head 0` and
  `t_full`, as `core-edge.sh` does, and `sink=head:0 t_env` (`t_env` has no `head` form).
  `flags-parse` has 101 checks: besides the tests above, `unrecognized` (the error text of the
  parser), the level (`setLogLevels`), and `log_lines`, which runs `Core.main` with stderr
  captured and compares the exact lines `--debug` and `--trace` write for one file (with
  `--no-config`, so the environment's `RIPGREP_CONFIG_PATH` does not matter). Those lines, and
  the suggestions, were also compared with rg's stderr (filtered to the `rg::` lines, without the
  hyperlink lines) over 23 invocations and 15 names: the same but for `metadata`. The shared
  files (`Defs.lean`'s header, the shared PORT_MAP.md rows) are left to P11.13, as
  "Parallelism" says.

### P11.13 `[x]` Sweep
- Depends on: P11.9a, P11.9b, P11.10, P11.11a, P11.11b, P11.12, all merged into `main`. It
  runs after every one of them, alone.
- What it does:
  - Ports the four `feature.rs` rgtests that need flags of two tasks (`--sort path`, P11.9a,
    with a P11.10 flag), into `rgtest-feature.sh` at their source positions:
    `f1138_no_ignore_dot`, `f1414_no_require_git`, `f1420_no_ignore_exclude`,
    `f1466_no_ignore_files`.
  - `testdata/diff/later-sweep.sh` (new): the flags of different tasks together. A
    configuration file holding `--sort path`, `--type-add`, `-L`, `--max-filesize`,
    `--ignore-file` (relative to the working directory), `-f` and `--debug`; `-f` with
    `--iglob`, `-t` and `--sort path`; `--sort path --files` with `--ignore-file` and
    `--no-require-git`; `--sortr modified` with `-f -`; `-L --no-messages` over a loop (exit
    2, nothing on stderr); `--no-ignore-messages` with a missing `--ignore-file`; `--debug`
    with `--sort`, `--type-list`, `-L`; `--type-list` with a configuration file.
  - TESTING.md section 5: every `rgtest!` ported or not applicable, but the four that wait for
    P11.14 and P11.15 (`f1_utf16_auto`, `f1207_auto_encoding`, `r210`, `json.rs`'s `notutf8`),
    named in the waiting list. The status table then reads: `misc.rs` 84 / 0 / 11,
    `feature.rs` 72 / 2 / 8, `regression.rs` 103 / 1 / 6, `binary.rs` 21 / 0 / 8,
    `multiline.rs` 8 / 0 / 0, `json.rs` 7 / 1 / 1 (ported / waiting / not applicable).
  - The rows left to it ("Parallelism"): PORT_MAP.md `flags/defs.rs`, `flags/hiargs.rs`,
    `misc.rs`, `feature.rs`, `regression.rs` (notes and status, from the six PROGRESS.md
    entries); the header of `Core/Flags/Defs.lean` (its count of `STUB` updates: none left
    for the later tier); README.md's status line; this section's Phases table row.
  - `Tests/Flags.lean`: `laterLongNames` holds the 51 later-tier names of SCOPE.md, one check
    that it has 51 entries, and the 13 skip-tier flags are still rejected
    (`unsupported_rejected`).
- Done when: `scripts/difftest.sh` over all files prints `0 failed`; `lake test` passes with
  every suite at 0 failed; `later-sweep.sh` prints `0 failed` with at least 20 cases; the four
  rgtests print `0 failed`; TESTING.md's table is as above; `grep -rn 'STUB (P11\.\(9\|1[012]\)'
  Leangrep` prints nothing and PROGRESS.md "Stubs" has no row for P11.9 to P11.12;
  `scripts/lint.sh` prints `lint: ok`.
- Note (session 109, run alone on `main`): done as written, with these differences.
  `later-sweep.sh` has 163 cases (floor 20): every group the plan lists, over a tree with a link
  to a directory, a file over 1 KiB, an ignore file and a pattern file (all hidden), and over a
  small loop. The four rgtests are 14 commands. `laterLongNames` was already the 51 names;
  the task added `skipLongNames`, the 51 and 13 counts, a check that every flag is in exactly one
  tier, and that the unsupported flags are the 13. The final tally was counted by a script:
  333 = 295 ported + 4 waiting + 34 not applicable. The four that wait (`f1_utf16_auto`,
  `f1207_auto_encoding`, `r210`, `notutf8`) stay in the waiting list, as above: P11.14 and
  P11.15 own them. `scripts/difftest.sh` prints `2014 passed, 0 failed` (1837 + 163 + 14).

### Parallelism (P11.9a to P11.13)

```
P11.9a ─┐
P11.9b ─┤
P11.10 ─┼──────────────────────────► P11.13 (after all six are merged)
P11.11a ┤
P11.11b ┴─► P11.12 ─────────────────┘
```

| Task | Depends on (why) | Files only it edits | Shared files it edits |
|---|---|---|---|
| P11.9a | P9.5, done | `Core/Flags/LowArgs.lean`, `Core/Main.lean`, `Tests/HiArgs.lean`, `rgtest-binary.sh`, `testdata/diff/later-walk.sh` (new), `testdata/diff/later.sh` (deleted) | `Core/Flags/Defs.lean`, `Core/Flags/HiArgs.lean` (`fromLowArgs`, `sort`, header), `Tests/Flags.lean`, `rgtest-misc.sh`, `rgtest-feature.sh`, `rgtest-regression.sh` |
| P11.9b | P8.5, done | `Tests/Walkdir.lean` (new); `Leangrep/Walkdir.lean` only if a test finds a bug | `Tests/Main.lean` |
| P11.10 | P9.5, done | `testdata/diff/later-filter.sh` (new) | `Core/Flags/Defs.lean`, `Tests/Flags.lean`, `rgtest-misc.sh`, `rgtest-feature.sh`, `rgtest-regression.sh` |
| P11.11a | P9.5, done | `Cli/Pattern.lean` (new), `Tests/CliPattern.lean` (new), `testdata/diff/later-patterns.sh` (new) | `Core/Flags/Defs.lean`, `Core/Flags/HiArgs.lean` (`Patterns.fromLowArgs`, header), `Tests/Flags.lean`, `Tests/Main.lean`, `Leangrep.lean`, `rgtest-feature.sh`, `rgtest-regression.sh` |
| P11.11b | P9.5, done | `Core/Flags/Config.lean` (new), `Tests/FlagsConfig.lean` (new), `testdata/diff/later-config.sh` (new) | `Core/Flags/Defs.lean`, `Core/Flags/Parse.lean`, `Tests/Flags.lean`, `Tests/Main.lean`, `Leangrep.lean`, `rgtest-feature.sh` |
| P11.12 | P11.11b (`Config.lean`, `parseLow`) | `Core/Logger.lean` (new), `Tests/FlagsParse.lean` (new), `Core/Haystack.lean`, `Core/Search.lean`, `testdata/diff/later-diagnostics.sh` (new) | `Core/Flags/Defs.lean`, `Core/Flags/Parse.lean`, `Core/Flags/Config.lean`, `Core/Flags/HiArgs.lean` (`State.new`, `Paths.fromLowArgs`, `fromLowArgs`'s threads line), `Tests/Flags.lean`, `Tests/Main.lean`, `Leangrep.lean` |
| P11.13 | all six | `testdata/diff/later-sweep.sh` (new) | `rgtest-feature.sh`, `Tests/Flags.lean`, `Core/Flags/Defs.lean` (header), every `.md` file |

Every task also edits `PLAN.md` (its own `[ ]` and a note under its own task),
`PROGRESS.md`, `TESTING.md` and `PORT_MAP.md`; all of these are shared.

In a parallel run each implementer works in its own git worktree, on that worktree's branch
made from `main` by the coordinator: it commits there, does not push and makes no other
branch, and the coordinator merges into `main` (D-019 as amended by A-16). Every "done when"
is checked in the worktree, so it holds without the other tasks.

- **May run at the same time, each in its own worktree:** P11.9a, P11.9b, P11.10, P11.11a,
  P11.11b. P11.12 starts when P11.11b is merged (it may then run beside any of the others
  still open). P11.13 starts when all six are merged, and runs alone.
- **How to keep the merges mechanical** (an implementer in a parallel run follows these; the
  person merging resolves each conflict as stated):
  - `Core/Flags/Defs.lean`: change only the `def`s of your own flags (each sits at its own
    place in Rust's order). Do not touch the header's count of `STUB` updates or of
    supported flags; P11.13 rewrites it.
  - Lists that every task adds to (`Tests/Main.lean`'s imports and suite list,
    `Leangrep.lean`'s imports, `laterLongNames`, the calls in `Tests/Flags.lean`'s `run`):
    add your entries as new lines of their own, at the end of the list (or before its
    closing `]`), never by re-wrapping existing lines. Conflict: keep both sides.
  - New test functions in `Tests/Flags.lean`: one block per task, after the last existing
    test of the same kind, with a comment `-- P11.N: ...`. Conflict: keep both blocks.
  - `unsupported_rejected`'s example line: P11.11a and P11.11b write the identical new line
    given in their tasks, so git merges it without a conflict.
  - `Core/Flags/HiArgs.lean`'s header bullet "Waiting for later-tier tasks" names P11.9 and
    P11.11: each task deletes only its own half; when both are merged, the bullet goes.
  - `rgtest-*.sh`: put each test at its Rust source position (as P11.5 to P11.8b did). Two
    tasks inserting at the same place: keep both, in source order.
  - `PROGRESS.md`: append one entry at the end; number it as the next session in your
    worktree. Conflict: keep both entries in merge order and renumber the later one. Delete
    only your own "Stubs" row; adjacent deletions that conflict: apply both. Your entry lists
    the deltas you made to TESTING.md's status table and case-file counts, and what the shared
    PORT_MAP.md rows should now say.
  - `TESTING.md`: the status table and the "Current files" line hold counts several tasks
    change. Conflict: start from the base and apply each side's delta (from the PROGRESS.md
    entries). Rows added to "Known divergences" and names removed from the waiting lists:
    keep both sides' changes.
  - `PORT_MAP.md`: edit only the rows that are yours alone: P11.9a `flags/lowargs.rs`,
    `main.rs`; P11.9b `walkdir-2.5.0/src/tests/`; P11.11a `pattern.rs`; P11.11b
    `flags/config.rs`, `flags/parse.rs`; P11.12 `logger.rs`, `haystack.rs`, `search.rs`,
    and after P11.11b `flags/config.rs`, `flags/parse.rs`; `binary.rs` (P11.9a). The rows
    several tasks share (`flags/defs.rs`, `flags/hiargs.rs`, `misc.rs`, `feature.rs`,
    `regression.rs`) keep the status they have (`in progress` for the first two, `done` for
    the test files, whose every test is already accounted for) and are rewritten by P11.13.
    `flags/config.rs` and `flags/parse.rs` are edited by P11.11b and then by P11.12, never at
    the same time.
  - `DECISIONS.md`: a new decision takes the next free D-number in your worktree. Two merged
    tasks with the same number: the later merge renumbers its own.
  - `SCOPE.md`, `README.md`: only P11.13 edits them.

### P11.14 to P11.16: UTF-16 transcoding, names and arguments that are not UTF-8

Specified in session 110 at the user's request (DECISIONS.md A-17), from the reference and from
rg 15.2.0; D-028 records what was read and seen, and why each choice below was made. They
replace the one-line P11.14 and P11.15 of session 0. P11.14 is two tasks, one per Rust crate
(rule 7): P11.14a and P11.14b. P11.15 waits for the user (DECISIONS.md Q-16, PR-6): under
PR-6's options A and B it is four tasks, P11.15a to P11.15d; under option C it is P11.15a
alone. P11.16 moved to P14.1 in session 80 and is done; there is no new P11.16.
"Parallelism (P11.14 and P11.15)" at the end of this section says which tasks may run at the
same time and how to merge them.

What session 110 found already ported, so these tasks do not redo it:

- `Leangrep/Searcher.lean` has `BomReader`: encoding_rs_io's `BomPeeker` with `strip_bom`, for
  the UTF-8 BOM only. It reads 3 bytes first, as Rust does, and `Searcher/IO.lean`'s `Stdin`
  depends on that. Also `sliceHasBom` (Rust's `slice_has_bom`: the three BOMs `for_bom` knows),
  `sliceNeedsTranscoding`, and `Config.bomSniffing` (default `true`; `HiArgs` never turns it
  off, which only `-E none` does, out of scope). `searchSlice` already sends a slice with a BOM
  to the reader path, and `searchReaderWith` already wraps the reader in both its branches
  (line buffer and multi-line). So P11.14b replaces one reader with another in one function.
- `Tests/SearcherMod.lean` has `uft8_bom_sniffing` and two `BomReader` checks.
- For P11.15: `Globset.Candidate` already holds bytes (`Candidate.new` is `path.toUTF8`, Rust's
  `from_path_lossy`), and so does the printers' `PrinterPath` (`PrinterPath.new` is
  `path.toUTF8`). Every other path is a `String`. Nothing reads raw arguments.

Rust paths: under `reference/encoding_rs-0.8.35/src/` and `reference/encoding_rs_io-0.1.7/src/`
for the two crates P11.14a fetches (D-002 as amended), under `reference/ripgrep/crates/`
otherwise. Every "seen on rg" below was run in session 110 the way `scripts/difftest.sh` runs a
case (`env -i`, empty `HOME`, `-j1 --no-mmap`, stdin `/dev/null` unless stated).

### P11.14a `[x]` encoding_rs: the UTF-16 decoder
- Depends on: P9.5 (done). Nothing else.
- First, the reference (D-002 as amended): add `encoding_rs`, `encoding_rs_io` and `cfg-if` to
  `LOCKED_CRATES` in `scripts/fetch-reference.sh` (versions and sha256 come from ripgrep's
  `Cargo.lock`: 0.8.35, 0.1.7, 1.0.4) and run it. In a worktree whose `reference` links to
  `main`'s, this adds the three directories there, which is harmless. `tools/oracle`: depend on
  `encoding_rs` by path (`../../reference/encoding_rs-0.8.35`) and add `[patch.crates-io]`
  entries for `encoding_rs` and `cfg-if` to their reference paths; run `cargo build --offline
  --release --manifest-path tools/oracle/Cargo.toml` once, which updates `Cargo.lock`; check
  that the lock file's diff only adds `cfg-if` and `encoding_rs`; then the build with
  `--offline --locked` must succeed. (Session 110 did this on a scratch copy, with
  `encoding_rs_io` too: the lock gained exactly the three packages, and both builds passed.)
- Rust (under `reference/encoding_rs-0.8.35/src/`):
  - `lib.rs`: `Encoding::for_bom` (`:2891`), `new_decoder_with_bom_removal` (`:3380`),
    `DecoderLifeCycle` (`:3536`), `BomHandling` (`:3565`), `CoderResult`, `DecoderResult`,
    `impl Decoder` (`:3734`; `Decoder::new` starts a UTF-16 decoder with `BomHandling::Remove`
    in `AtUtf16LeStart` or `AtUtf16BeStart`, `:3745-3748`), `max_utf8_buffer_length`, and
    `decode_to_utf8` (`:3960`: the replacement loop; each `Malformed` writes `EF BF BD`).
  - `macros.rs`: `public_decode_function!` (`:1283`), which writes
    `decode_to_utf8_without_replacement` and the BOM life cycle
    (`decode_to_utf8_after_one_potential_bom_byte`, `..._after_two_potential_bom_bytes`,
    `..._checking_end`, `..._checking_end_with_offset`); `decoder_function!` (`:10`) and
    `decoder_functions!` (`:73`), the loop every variant decoder runs.
  - `utf_16.rs`: `Utf16Decoder` (`:14-195`) and the four blocks it hands to
    `decoder_functions!` (pending BMP unit, fast path, end of input, one byte), and
    `max_utf8_buffer_length` (`:52`).
  - `handles.rs`: `ByteSource`, `Utf8Destination` (`check_space_bmp` `:946`: 3 bytes of room;
    `check_space_astral` `:954`: 4; the write handles), `Utf8Destination::copy_utf16_from`
    (`:1124`), `convert_unaligned_utf16_to_utf8` (`:285`: does nothing with less than 4 bytes
    of room; copies ASCII while there is room; holds back a high surrogate that ends the
    source), `copy_unaligned_basic_latin_to_ascii` (port the portable `_alu` one, `:209`;
    rg's build may use the SIMD one, `:240`: the golden data, made by the same build, settles
    any difference), `UnalignedU16Slice`.
  - `variant.rs`: only the `Utf16` arm of `VariantDecoder`.
- Lean (pure core; names as D-021 says):
  - `Leangrep/EncodingRs.lean`: `Encoding` with the three values rg can meet without
    `--encoding` (`UTF_8`, `UTF_16LE`, `UTF_16BE`) and `forBom`; `newDecoderWithBomRemoval`
    (for the two UTF-16 encodings: rg never builds a UTF-8 decoder, D-028); `Decoder` (life
    cycle, variant, encoding); `CoderResult`, `DecoderResult`;
    `decodeToUtf8WithoutReplacement`, `decodeToUtf8`, `maxUtf8BufferLength`. Lean-specific:
    Rust writes into the caller's `dst`; a Lean call takes the source (`ByteArray` and a start
    offset, so that callers do not copy), the room `dst` has (`Nat`) and `last`, and returns
    the result, `read`, `written`, `hadErrors`, the written bytes (`written` of them) and the
    decoder's new state.
  - `Leangrep/EncodingRs/Utf16.lean`: `Utf16Decoder`, with the macros written out once as
    functions.
  - `Leangrep/EncodingRs/Handles.lean`: the `handles.rs` pieces above.
  - Left out, each named in its module's header: the encoder; every other variant and
    `utf_8.rs`; the life-cycle states that only a sniffing (`new_decoder`) or UTF-8 decoder
    reaches (`AtStart`, `AtUtf8Start`, `SeenUtf8First`, `SeenUtf8Second`,
    `ConvertingWithPendingBB`); `decode_to_utf16` and every UTF-16 destination; `mem.rs`.
  - `Leangrep.lean` imports the modules. CLAUDE.md's crate table gains the row
    `encoding_rs | Leangrep.EncodingRs, Leangrep.EncodingRs.* | yes`.
- Tests:
  - Suite `encoding-rs` (new, `Tests/EncodingRs.lean`), ported from `utf_16.rs`'s tests:
    - `test_utf_16_decode`, 18 of its 20 calls. Its helper `decode_without_padding`
      (`testing.rs:34`) runs `decode_to_utf8` with every split point of the input
      (`decode_to_utf8_impl` `:142`, `decode_to_utf8_with_boundary` `:154`, room
      `max_utf8_buffer_length`), then `decode_to_utf16` and `decode_to_string`: port the
      `decode_to_utf8` part. The helper builds `new_decoder()`, which sniffs; on these 18
      inputs (none starts with the other byte order's BOM or with `EF`) a removing decoder
      takes the same path, so the port uses `newDecoderWithBomRemoval` and says so. The two
      calls with the other byte order's BOM (`decode_utf_16le(b"\xFE\xFF\x00\x61\x00\x62", ..)`
      and its BE twin) need sniffing: not ported.
    - `test_utf_16le_decode_near_end` and `test_utf_16be_decode_near_end`, which call
      `decode_to_utf8` with 4 bytes of room: literally, with the removing decoder (no BOM in
      their input).
    - Not ported, listed in the suite's header: `test_utf_16_encode` (no encoder); the eight
      tests that decode to UTF-16 (`test_utf_16{be,le}_decode_one_by_one`,
      `..._three_at_a_time`, `..._bom_prefixed_split_byte_pair`, `..._bom_prefix`). The golden
      data below feeds their inputs the same ways, to UTF-8.
  - Golden data: a new `tools/oracle` subcommand `utf16` and corpus `scripts/utf16-corpus.py`
    (`scripts/gen-golden.sh utf16`, `testdata/golden/utf16.jsonl`, TESTING.md section 3).
    A `decode` record runs one decoder from `new_decoder_with_bom_removal` (LE or BE) through a
    list of calls, each with a slice of the input, a room and `last`, and records each call's
    result, read, written, `had_errors` and output bytes (hex). The corpus covers: no BOM, each
    BOM, a doubled BOM, the other order's BOM after one, a BOM cut after its first byte, a BOM
    alone; every surrogate case (a pair, high then BMP, high then high, lone low, high at the
    end, high and an odd byte at the end); an odd trailing byte; U+0000; runs of ASCII, of 2-
    and 3-byte BMP and of astral characters; the inputs of the eight tests not ported, fed one
    byte and three bytes at a time; rooms 0 to 8, 16, 4096 and 8192; for inputs up to 12 bytes
    every split point; and random inputs and splits from a fixed seed. At least 2,000 calls.
- Done when: `lake test -- encoding-rs` prints 0 failed and 0 skipped, with the three ported
  tests and every `decode` record of `utf16.jsonl` (at least 2,000 calls); `scripts/gen-golden.sh
  utf16` writes the committed file unchanged; the oracle builds with `--offline --locked`; and
  the four commands of CLAUDE.md "Build and test" pass as usual.

- Note (session 111, run in a parallel worktree, A-16): done as written, with these differences.
  A call takes a stop offset as well as the start one (D-029: P11.14b decodes `buf[pos..buflen]`).
  `Encoding.newDecoderWithBomRemoval` is an `Option` (`none` for `UTF_8`). `..._after_two_potential_bom_bytes`
  is not ported (only a UTF-8 decoder reaches it). The two panics a corpus
  could hit are listed in D-029: a call after the decoder finished, and a call of room under 4
  right after a lone first BOM byte; the corpus avoids both. `utf16.jsonl` has 6,422 `decode`
  records and 23,589 calls (3.1 MB; the floor was 2,000 calls), with and without replacement
  (`decode_to_utf8` and `decode_to_utf8_without_replacement`), each driven by a cursor over the
  input; `lake test -- encoding-rs` prints `23872 passed, 0 failed, 0 skipped` (13 API checks, 248
  split-point checks of `test_utf_16_decode`, 20 of the two `near_end` tests, 23,589 calls, the
  count check and a throughput check: 574 KiB in 8 KiB pieces take 11 to 13 ms). `Cargo.lock` gained `cfg-if` and `encoding_rs` and a line in `oracle`'s
  dependencies; `encoding_rs_io` joins it in P11.14b. Seven mutations of the port were each
  caught (192, 55, 155, 925 and 157 failures, and two aborts on the decoder-finished panic).

### P11.14b `[x]` encoding_rs_io: the BOM-sniffing reader, and rg's UTF-16 search
- Depends on: P11.14a.
- Rust:
  - `reference/encoding_rs_io-0.1.7/src/lib.rs`: `DecodeReaderBytesBuilder` (`:104`,
    `build_with_buffer` `:149`: an error below 4 bytes of buffer, and `has_detected`),
    `DecodeReaderBytes` (`:355`) and its `read` (`:384`), `transcode` (`:427`),
    `tiny_transcode` (`:474`), `detect` (`:502`), `fill` (`:526`).
  - `reference/encoding_rs_io-0.1.7/src/util.rs`: `TinyTranscoder` (`:26`, 7 bytes;
    `transcode` `:58`), `BomPeeker` (`:107`, `peek_bom` `:134`, `read` `:150`), `PossibleBom`
    (`:180`; `as_slice` `:195` strips 2 bytes for either UTF-16 BOM and 3 for UTF-8;
    `encoding` `:210` needs 3 bytes read, so a file of exactly `FF FE` gets no decoder but
    still loses the BOM), `read_full` (`:225`).
  - `searcher/src/searcher/mod.rs`: `SearcherBuilder::build` (`:322-328`: no encoding,
    `utf8_passthru(true)`, `strip_bom`, `bom_override(true)` and `bom_sniffing` set to
    `bom_sniffing`, an 8 KiB buffer `:333`), `search_reader` (`:740-761`), and
    `fill_multi_line_buffer_from_file` (`:946-949`), which decodes too.
- Lean:
  - `Leangrep/EncodingRsIo.lean` (new, pure core): `DecodeReaderBytesBuilder` with
    `stripBom` and `bomSniffing`; `utf8Passthru` is always on and `encoding` and
    `bomOverride` are left out (D-028: rg passes no encoding, and without one `bom_override`
    changes nothing), said in the header. `buildWithBuffer` takes the buffer's size.
    `DecodeReaderBytes R` with a `Reader` instance (`Searcher.Reader`, from
    `Searcher/Api.lean`, which this module imports: it is the port's `io::Read`), and
    `TinyTranscoder`, `BomPeeker R`, `PossibleBom`, `readFull`. A literal port of
    `transcode`'s loop: decode what the 8 KiB internal buffer holds (`pos`, `buflen`); if that
    call wrote nothing, `fill` (one underlying read, after moving the unread tail to the
    front) and decode again; return as soon as a call wrote bytes, and flush with `last` at
    the end of the input. So the first `read` after a UTF-16 BOM decodes the lone third byte
    (nothing), refills, and returns about 4 KiB; a `read` returns 0 only at the end. `fill`'s
    `assert!` is a `panic!` with `-- unreachable:`, as Rust asserts it; the tiny path serves a
    caller that asks for fewer than 4 bytes. The read sizes are visible in rg's output
    (D-028), so do not decode more, or less, per `read` than Rust does.
  - `Leangrep/Searcher.lean`: `BomReader` and `UTF8_BOM` go; `searchReaderWith` builds a
    `DecodeReaderBytes` as `SearcherBuilder::build` configures it, with a buffer of
    `8 * 1024`, in place of the `BomReader`. The header's "Transcoding ... is replaced by
    `BomReader`" bullet goes. `Searcher/Searcher.lean`: `bomSniffing`'s comment.
  - `Leangrep.lean` imports the module. CLAUDE.md's crate table gains `encoding_rs_io |
    Leangrep.EncodingRsIo | yes`.
- Facts seen on rg 15.2.0 (session 110; D-028). `le`/`be` below mean the text in UTF-16LE or
  BE after its BOM; `t` is `foo bar\nbaz\nquux foo\n`.
  - `-n foo` on `le(t)` and `be(t)`: lines 1 and 3. `-b -o foo`: `0:foo`, `17:foo`. `-b -n
    baz` on `be(t)`: `2:8:baz`. `--column -n foo`: `1:1:foo bar`, `3:6:quux foo`. `--json
    baz`: `"absolute_offset":8`, `"bytes_searched":21`; `--stats -c foo`: `21 bytes searched`.
    `-U -n 'bar\nbaz'`: lines 1 and 2. `--crlf -n 'foo$'` on `le("a\r\nfoo\r\n")`: `2:foo\r\n`;
    without `--crlf`, exit 1. `-o -b` of U+1F600 after `x `: `2:😀`. Stdin (`-n foo -`):
    the same as the file.
  - Malformed input (bytes after an `FF FE` BOM): `a`, U+D800, `b`, `\n` gives `1:a�b`;
    a lone U+DC00 the same; `a b \n c` with an odd byte `c` at the end gives `1:ab` and
    `2:�`; U+D800 at the end gives `2:�`; U+D800 and an odd byte at the end give one
    `�`. A file `FF FE` alone: nothing, exit 1. `FF FE 61`: `1:�`. `FF FE FF FE`
    then `foo\n`: `1:foo`. `FF FE FE FF` then `foo\n`: `1:￾foo`.
  - Binary detection runs on the transcoded bytes: `a`, U+0000, `b` prints `binary file
    matches (found "\0" byte around offset 1)`; with `-a`, `1:a\0b`. A UTF-16LE file without
    a BOM (`f\0o\0o\0\n\0`): `-n f` gives the binary message at offset 1, `-n foo` exit 1.
  - Read sizes: a file (`late`) of `foo first\n`, 400 lines `line N filler text\n`, `x\0y\n`,
    then 50 lines `foo after N\n`, in UTF-16LE with a BOM (17,896 bytes): named, `-n foo`
    prints `1:foo first` and `binary file matches (found "\0" byte around offset 8303)`;
    walked, `late.txt:1:foo first` and `late.txt: WARNING: stopped searching binary file
    after match (found "\0" byte around offset 8303)`; on stdin, the match and the binary
    message, as for the UTF-8 text on stdin (stdin is read 8 KiB at a time, P10R.3). The UTF-8
    text as a named file prints only the message, walked nothing. With 3,000 filler lines
    (`vlate`, 131,098 bytes; the NUL at 64,904 of the output) the same: the UTF-16 file prints
    `1:foo first` and the message, named or on stdin; the UTF-8 file named only the message.
- Tests:
  - Suite `encoding-rs-io` (new, `Tests/EncodingRsIo.lean`). From `util.rs`:
    `tiny_utf16_normal`, `tiny_utf16_invalid`, `peeker_empty`, `peeker_one`, `peeker_two`,
    `peeker_three`, `peeker_four`, `peeker_one_at_a_time`, `peeker_without_bom`,
    `peeker_without_bom_nobom`. From `lib.rs`: `trans_utf16_bom` (all but its third block,
    which needs a UTF-8 decoder: `utf8_passthru` off with a UTF-8 BOM), `trans_utf16_basic`,
    `trans_utf16_basic_without_bom`, `trans_utf16_smallbuf`, `trans_utf16_incomplete`,
    `trans_utf16_minimal_buffer_normal_caller_buffer`, `trans_utf16_minimal_buffers`,
    `trans_utf16_byte_api`, `trans_utf16_no_sniffing`, `trans_utf16_no_sniffing_strip_bom`,
    `trans_utf16_minimal_buffer_byte_api`, `buffer_too_small`, `trans_simple_auto` (an
    unknown label is no encoding). Rust's `bytes()` is reading one byte at a time. Not ported,
    listed in the header (each sets an encoding, which only `--encoding` does):
    `trans_utf16_bom_override`, `trans_utf16_no_sniffing_encoding_override`,
    `trans_utf16_no_sniffing_encoding_override_strip_bom`, and the ten other
    `test_trans_simple!` cases.
  - Golden data: `tools/oracle` depends on `encoding_rs_io` by path
    (`../../reference/encoding_rs_io-0.1.7`; `Cargo.lock` gains only `encoding_rs_io`, updated
    as in P11.14a), and `utf16` gains `reader` records (P11.14a's subcommand and corpus): a
    `DecodeReaderBytes` built as `SearcherBuilder::build` builds it (8 KiB buffer) over an input
    read like a file (each underlying read returns what is asked, up to the end), read with a
    cycle of caller sizes (1, 2, 3, 4, 7, 100, 4096, 65536, and the sizes `LineBuffer` asks
    for on the `late` file) until it returns 0; each read's length and bytes are recorded.
    Inputs: the `decode` corpus with each BOM in front, the UTF-8 BOM, no BOM, and the `late`
    file. At least 300 records.
  - Suite `searcher`: `Tests/SearcherMod.lean`'s two `BomReader` checks test
    `DecodeReaderBytes` instead (same names); add `searchSlice` and `searchReader` on a
    UTF-16LE and a UTF-16BE slice (lines and byte counts as rg reports them above).
  - `testdata/diff/later-utf16.sh` (new), at least 40 cases, each group below at least once:
    every fact above (both byte orders, `-n`, `-c`, `-o`, `-b`, `--column`, `-v`, `-C1`,
    `--passthru`, `-l`, `--count-matches`, `--json` and `--stats` through `t_timed`, `-U`,
    `--crlf`, an astral character); every malformed input above; binary detection with and
    without `-a`, and a file without a BOM; the read-size files `late` and `vlate` named,
    walked and on stdin (`t_stdin`), in both byte orders, and with `-c` and `-U`; a UTF-8 BOM
    file of the same size (the pass-through path). Build the big files in the case file with a
    loop and `iconv -f UTF-8 -t UTF-16LE` (or BE) after `printf '\xff\xfe'`.
  - rgtests at their source positions in `rgtest-feature.sh`: `f1_utf16_auto` (after
    `f1_sjis`'s place) and `f1207_auto_encoding` (`feature.rs:858`; it asserts only exit
    code 1, which the harness compares with the rest).
- Done when: `lake test -- encoding-rs-io` prints 0 failed and 0 skipped with the 23 tests
  named and every `reader` record; `lake test -- encoding-rs searcher` pass; `later-utf16.sh`
  prints `0 failed` with at least 40 cases covering every group above; the two rgtests print
  `0 failed`; TESTING.md's status table reads `feature.rs` 74 / 0 / 8; `grep -rn BomReader
  Leangrep Tests` prints nothing; DECISIONS.md D-017 says UTF-16 BOM files are transcoded;
  SCOPE.md's row is marked done; and the four commands of CLAUDE.md "Build and test" pass.

- Note (session 112, run in a parallel worktree, A-16): done as written, with these differences.
  `BomPeeker` also has a `Reader` instance (Rust's `io::Read for BomPeeker`); a read of 0 bytes
  returns nothing without asking the underlying reader (the class says `n > 0`); `readFull`,
  `peekBom` and `read` run in `ExceptT String m`. `sliceHasBom` is `Encoding.forBom` (Rust's own
  body), so `UTF8_BOM` and `sliceHasBom`'s three comparisons went with `BomReader`. The reader
  records: `utf16.jsonl` has 4,439 `reader` records and 44,298 reads beside the 6,422 `decode`
  records (which are byte-identical to P11.14a's: `git diff --numstat` shows 4,439 lines added,
  0 deleted); `scripts/gen-golden.sh utf16` writes the committed file unchanged; `Cargo.lock`
  gained only `encoding_rs_io`. `LATE_ASKS` of the corpus is what `LineBuffer` asks on `late`
  (`[65536, 65521, 65520]`, measured by the suite with a logging reader; the suite checks that a
  record reads at those sizes). `lake test -- encoding-rs-io` prints `44412 passed, 0 failed, 0
  skipped` (23 named tests, 36 `D-029 preconditions` checks, 44,298 golden reads and the count
  checks). The first golden run matched: no divergence between the port and the crates was
  found. 11 mutations of the port: nine were caught (162 to 29,616 failures, one run aborted on a
  decoder panic); two survive and are equivalent (DECISIONS.md D-029). `later-utf16.sh` has 87
  cases and passes against rg; run against the binary from before this task it fails 69 of
  them. The `max matches reader` test of `searcher-mod` passed unchanged: with BOM sniffing off
  the decoder still reads 3 bytes first (`BomPeeker::with_bom` peeks), unlike the old
  `BomReader`, and the search stops in the first buffer all the same; its comment says so.

### P11.15: file names and arguments that are not UTF-8

**Answered 2026-11-20 (DECISIONS.md A-18, session 113): option A (the C shim) and part 2a (the
escape inside `String` paths).** Read P11.15b to P11.15d as option A: their option B paragraphs
and the "Under option C" paragraph below do not apply, and no task splits for part 2b. PR-6 is
accepted and Q-16 closed. P11.15a applied the answer: part 1's FFI policy has its exception,
D-008 is amended. What follows is the text written before the answer. Lean v4.35.0 decodes `main`'s
arguments and `readDir`'s names lossily and has no byte-path API (D-028). PR-6 proposes:
arguments from `/proc/self/cmdline` (no FFI); listing and opening by a C shim (option A,
recommended) or subprocesses (B), or not at all (C); and an escape that carries such bytes in
the port's `String` paths (part 2a, recommended), which changes no `Api.lean`. The tasks below
assume part 2a. Under part 2b (paths as `ByteArray`), P11.15c and P11.15d change three
`Api.lean` files and each splits again (rule 7) before it starts.

The session that starts the first P11.15 task records the user's answer as A-18 in
DECISIONS.md, applies it (part 1's FFI policy under A; D-008 amended under 2a; SCOPE.md's row
under C) and sets PR-6's status.

Under option C, P11.15a is the only task, and it also: moves `r210` and `notutf8` from the
waiting list to "not applicable" in TESTING.md (reason: D-008, A-18), so the table reads
`regression.rs` 103 / 0 / 7 and `json.rs` 7 / 0 / 2; moves SCOPE.md's row to the skip tier;
records `-H test foo\xffbar` (rg prints the match, leangrep exits 2) under "Known divergences";
and updates PORT_MAP.md's `regression.rs` and `json.rs` rows.

### P11.15a `[x]` Arguments that are not UTF-8
- Depends on: P9.5 (done) and Q-16's answer (any option, with PR-6 part 2a).
- Rust: `core/flags/defs.rs` `convert::str` and `convert::string` (`:7580-7592`; `usize` and
  `u64` call `str` first, `:7594-7600`) and every call of them (`grep -n
  'convert::str\|convert::string' defs.rs`: about 25); `hiargs.rs:1002` (`pattern given is not
  valid UTF-8`); `lowargs.rs:484`, `:562`, `:596` (the three separators); `config.rs`
  (`parse_reader`: on Unix a line that is not UTF-8 is kept as an `OsString`, `:137-160` is its
  test `error`); `main.rs`/`flags/parse.rs` take `std::env::args_os()`.
- Lean:
  - `Leangrep/Os.lean` (new, pure): PR-6 part 2a's `decode`, `encode`, and `toStr?`
    (`OsStr::to_str`: `String.fromUTF8? (encode s)`). The module header states the escape and
    its three properties.
  - `Leangrep/Os/IO.lean` (new): `argsOs : List String → IO (List String)`, the arguments from
    `/proc/self/cmdline` (split on NUL, `argv[0]` dropped, each `decode`d), or the list
    `main` got when that file cannot be read or holds a different number of arguments. The
    root `Main.lean` calls it and passes the result to `Core.main`. Not inside `Core.main`:
    `Tests/Flags.lean` and `Tests/FlagsParse.lean` call `Core.main` with their own lists, and
    it would read the test driver's command line instead.
  - `Core/Flags/Defs.lean`: `convert.str` and `convert.string` (`value is not valid UTF-8`),
    called where Rust calls them, and first in `convert.u64` and `convert.usize`.
    `Core/Flags/HiArgs.lean`: positional patterns through `Os.toStr?` (`pattern given is not
    valid UTF-8`). `Core/Flags/LowArgs.lean`: the three separators as Rust converts them.
    `Core/Flags/Config.lean`: a line that is not UTF-8 is `decode`d and kept (Rust's Unix
    branch), no longer reported and dropped; its header and D-027's bullet say so.
  - Paths given as arguments keep their escapes and still fail to open until P11.15c.
- Tests:
  - Suite `os` (new, `Tests/Os.lean`): `encode (decode b) = b` for every byte string up to 3
    bytes and 10,000 random ones up to 64 bytes (fixed seed); `decode b = String.fromUTF8! b`
    for valid UTF-8 without U+10FF80 to U+10FFFF; each of those 128 code points escaped as its
    4 bytes; `encode` over `++`; `toStr?`.
  - `flags-config`: config.rs's Unix `error` test (`quux`, `foo\xFFbar`, `baz`, no error) in
    place of the non-Unix one.
  - `flags`: `convert.str` and `convert.string` on an escaped value.
  - `testdata/diff/later-nonutf8.sh` (new), at least 15 cases now: a positional pattern, `-e`,
    `-g`, `--iglob`, `-t` after `--type-add`, `-r`, `--colors`, a separator flag, `-m` and
    `-A` with a byte that is not UTF-8 (each exit 2 in rg; check each before writing it), the
    configuration line of TESTING.md's row (`RIPGREP_CONFIG_PATH=u hello h`), a valid argument
    with U+10FFFF in it.
- Done when: `lake test -- os flags flags-config` print 0 failed; `later-nonutf8.sh` prints
  `0 failed` with at least 15 cases; TESTING.md's "Known divergences" has no row for the
  configuration line, the pattern, `-e` or `-g`; and the four commands pass. Under option C,
  also the extra items above.
- **Done in session 113** (A-18: option A, part 2a, so none of the option C items). Every clause
  held: `lake test -- os flags flags-config` print 0 failed (`os` 111, `flags` 1809,
  `flags-hiargs` 208, `flags-config` 21, `flags-parse` 101, no skips); `later-nonutf8.sh`
  prints `82 passed, 0 failed`; the three rows are gone from TESTING.md; `scripts/difftest.sh`
  prints `2096 passed, 0 failed` (2014 + 82). Differences from the text above: `convert.str`
  and `convert.string` return the text (`Os.toStr?`), not the value, so that a valid argument
  with U+10FFFF is one character; `parseReader` still returns an error array, always empty on
  Unix (Rust's type); the number converters and `convert.humanReadableU64` call `str` first, as
  Rust does (the plan named only `u64` and `usize`); the five skip-tier flags that convert in
  Rust keep an empty `update` (they are rejected after parsing anyway); `Tests/HiArgs.lean` is
  unchanged, and the positional pattern is covered by `later-nonutf8.sh`. See PROGRESS.md
  session 113.

### P11.15b `[x]` The OS layer: listing and opening by bytes (option A or B)
- Depends on: P11.15a, and Q-16 answered A or B.
- What `Leangrep/Os/IO.lean` gains (the same signatures under A and B; every path is an
  escaped `String`, and a path without escapes may go to the standard library):
  `readDir : String → IO (Array (String × IO.FS.FileType))` (names `decode`d; the file type
  without following links, as walkdir's), `openRead : String → IO IO.FS.Handle`, `metadata`
  and `symlinkMetadata : String → IO IO.FS.Metadata`, `realPath : String → IO String`.
- Option A: `c/leangrep_os.c` (new): `readdir` (names as bytes, `d_type`, falling back to
  `lstat` for `DT_UNKNOWN`), `open` (`O_RDONLY | O_CLOEXEC`, returning the descriptor, which
  `openRead` opens as `/proc/self/fd/<n>` with `IO.FS.Handle.mk` before the shim closes it),
  `stat`, `lstat` (the fields of `IO.FS.Metadata`), `realpath` (bytes). Errors come back as
  `IO.Error`s built from `errno` with `lean_decode_io_error` (exported by `lean/lean.h`, as
  the runtime's own file functions do; stderr text is not compared, D-015). `lakefile.toml` becomes `lakefile.lean` with the same targets plus a
  `target` that builds `c/leangrep_os.c` with `buildO … "cc"` and the Lean include directory,
  and an `extern_lib` (the scratch project of D-028 is the pattern). `scripts/lint.sh`: the
  `@[extern]` rule also allows `Leangrep/Os/IO.lean`. CLAUDE.md: the build needs a C compiler
  with libc headers; `c/` in the layout.
- Option B: the same functions by subprocess, with absolute program paths: `readDir` calls the
  standard library and, when a name has U+FFFD, `/usr/bin/find DIR -mindepth 1 -maxdepth 1
  -printf '%y %f\0'` through a piped `IO.Process.spawn`; for a path with escapes, `openRead`
  streams `/bin/sh -c 'exec /usr/bin/cat -- "$(printf ...)X"'` (every byte octal-escaped, the
  `X` trick of D-028), `metadata` and `symlinkMetadata` parse `/usr/bin/stat -c` (with and
  without `-L`), `realPath` `/usr/bin/realpath -z`. CLAUDE.md: those programs are needed at run
  time for such names.
- Tests: suite `os` gains a temporary directory with `foo\xffbar`, `ok`, a directory named
  `d\x80`, a link to it and a file with U+10FFFF in its name: listing, opening, both metadata,
  `realPath`, and the escaped names round-tripping.
- Done when: `lake test -- os` prints 0 failed with those checks; `lake build` builds the shim
  under option A from a clean `.lake`; and the four commands pass.
- **Done in session 114** (option A). Every clause held: `lake test -- os` prints `os: 194
  passed, 0 failed, 0 skipped` (111 before, 83 new); `lake build` from a fresh clone of the
  commit (no `.lake`) builds `leangrep_os.o` and the static library and prints `Build completed
  successfully (366 jobs).`; the four commands pass (`scripts/difftest.sh` prints `2096 passed,
  0 failed`: nothing calls the new functions yet). Differences from the text above: `openRead`
  opens a path with no escape character (and no NUL) with `IO.FS.Handle.mk`, so an ordinary file
  costs no extra `open` and needs no `/proc`; `readDir`, `metadata`, `symlinkMetadata` and
  `realPath` always use the shim (one code path, compared with the standard library by the
  tests); `openReadShim` is public for the tests; the shim has `close` (Lean opens `/proc/self/fd/<n>` itself, so the
  descriptor outlives `open`) and one `stat` with a `follow` flag for `stat` and `lstat`; the shim returns flat bytes and Lean builds `Metadata` (no Lean
  object layout in C); a NUL in a path is `invalid argument`; lint also lets `Os/IO.lean` use
  `opaque`. The ABI facts and these choices are D-030. See PROGRESS.md session 114.

### P11.15c `[x]` Paths given on the command line (option A or B)
- Depends on: P11.15b.
- Rust: the places that take a path argument's bytes: `searcher/src/searcher/mod.rs`
  `search_path`; `ignore/src/walk.rs` (a root's metadata, `add_ignore`); `cli/src/pattern.rs`
  `patterns_from_path`; `core/flags/config.rs` (`RIPGREP_CONFIG_PATH` through `var_os`);
  `printer/src/util.rs` `PrinterPath::new` (`as_bytes`); `printer/src/jsont.rs`
  `Data::from_path` (`to_str`, else bytes).
- Lean: `Searcher/IO.lean` `searchPath` opens through `Os.IO.openRead`; `Walkdir.lean` a root's
  metadata through `Os.IO`; `Ignore/IO/Walk.lean` `addIgnore` and `Cli/Pattern.lean`
  `patternsFromPath` read through it; `Core/Flags/Config.lean` reads `RIPGREP_CONFIG_PATH` from
  `/proc/self/environ` (`decode`d; `IO.getEnv` when that file cannot be read);
  `Printer/Util.lean` `PrinterPath.new` and `Printer/Jsont.lean` `Data.ofPath` use `Os.encode`
  (`ofPath`: text when `Os.toStr?` succeeds, else bytes).
- Tests: rgtest `r210` at its position in `rgtest-regression.sh` (`-H test foo\xffbar`, rg prints
  `foo\xffbar:test`); `later-nonutf8.sh` gains at least 15 cases (session 110 ran only `r210`'s
  command, `--files` and `--json` on rg: check each of the others on rg before writing it):
  such a path with `-H`,
  `--files`, `-l`, `-c`, `--json` (the path as `bytes`), `--vimgrep`, `--color always`,
  `--null`; as `-f` and `--ignore-file`; as `RIPGREP_CONFIG_PATH`; a directory with such a name
  given as a root (its UTF-8 children are listed by the standard library until P11.15d).
- Done when: `r210` prints `0 failed`; `later-nonutf8.sh` prints `0 failed` with at least 30
  cases; TESTING.md's table reads `regression.rs` 104 / 0 / 6; and the four commands pass.
- **Done in session 115** (option A). Every clause held: `scripts/difftest.sh
  testdata/diff/rgtest-regression.sh` prints `177 passed, 0 failed` with `r210` at its place
  (the binary of session 114 gave `176 passed, 1 failed`); `later-nonutf8.sh` prints `232 passed,
  0 failed` (82 + 150 new, every one run on rg first); TESTING.md's table reads `regression.rs`
  104 / 0 / 6; the four commands pass (see PROGRESS.md session 115 for the counts). Differences
  from the text above, and what else was wired (the text under-listed the call sites; D-030 lists
  them all):
  - Every caller that stats, resolves or reads a path goes through `Os.IO`, the walker's included
    (plan: P11.15d), because a path can now hold an escape and a *valid* name with U+10FFFF is one:
    `Walkdir.push` makes the names of Lean's `readDir` OS strings, and a consumer left on the
    standard library or `toUTF8` broke that name (found by a check after the first version of this
    task; guarded by the new cases `later-nonutf8.sh` "A valid name with U+10FFFF ... found by the
    walker"): `Globset.Candidate.new` (`Os.encode`), `skipFilesize`, `pathEquals`, `stdoutHandle`,
    `checkLoop` and `Ignore/IO/Dir.lean`'s `FileSystem` instance.
  - `Walkdir.push` lists a directory whose path has an escape character through `Os.IO.readDir`,
    and every other directory as before: the plan's "its UTF-8 children are listed by the standard
    library" cannot hold, since Lean's `readDir` cannot open such a root.
  - Also through `Os.IO`: `Walkdir.DirEntry.fromPath` (every entry's `lstat`), `HiArgs`'
    `is_one_file` (without it a lone directory root counts as one file and prints no names) and
    the mtime of `--sort modified`, `Haystack.isDir`, `walkdirIsDir`, `Walk.next`'s `is_dir`,
    `build`'s `is_file`, and `GitignoreBuilder.addPath` (the reader `--ignore-file` goes through)
    instead of editing `addIgnore` alone. `Os.IO` gained `getEnvOs` (with the pure
    `Os.environLookup`) and `isDir`.
  - `Data.ofPath` is `Data.ofBytes (Os.encode path)`, which is `from_path`'s `to_str`-else-bytes.
  - Left for P11.15d: names read by Lean's `readDir` from an ordinary directory when they hold a
    byte that is not UTF-8 (the walker still reports an error for such an entry), listing every
    directory through the shim (with `d_type`), the byte order of `sort_by_file_name` and
    `pathCmp`, and the `DT_UNKNOWN` limit of D-030. See PROGRESS.md session 115.

### P11.15d `[x]` Names read from directories (option A or B)
- Depends on: P11.15c.
- Rust: walkdir's `read_dir` loop and its sort by file name (`OsStr` order); `ignore/src/walk.rs`
  (`skip_entry`, the stdout check, `skip_filesize`); `ignore/src/dir.rs` (reading the ignore
  files of a directory); `globset/src/lib.rs` `Candidate::new` (path bytes); `hiargs.rs` `sort`
  (`Path::cmp` on bytes).
- Lean: `Walkdir.lean` lists through `Os.IO.readDir`, takes file types and the loop check's
  `realPath` from `Os.IO`, and sorts names on their `Os.encode`d bytes; `Ignore/IO/Walk.lean`
  and `Ignore/IO/Dir.lean` (`FileSystem`'s `IO` instance) go through `Os.IO`; `Globset.lean`
  `Candidate.new` uses `Os.encode`; `Core/Flags/HiArgs.lean` `pathCmp` compares encoded bytes.
- Tests: rgtest `notutf8` at its position in `rgtest-json.sh`; `later-nonutf8.sh` gains at least
  15 cases (session 110 ran the walk, `--files`, `--sort path`, `--json` and `-g '*.txt'` on rg:
  check each of the others on rg before writing it): a walk over `ok`, `foo\xffbar`, `sub/a\x80.txt` (default order, `--sort path`,
  `--sortr path`, `--files`, `--json`), `-g '*.txt'` and `-g 'foo*'` matching such names, a
  `.gitignore` naming one (`printf` the bytes into it), `-L` through a link with such a name,
  `--max-filesize`, a name with U+10FFFF.
- Done when: `notutf8` prints `0 failed`; `later-nonutf8.sh` prints `0 failed` with at least 45
  cases; TESTING.md's table reads `json.rs` 8 / 0 / 1 and its waiting list is empty; D-008 has
  no "known divergence" left for names; SCOPE.md's row is marked done; and the four commands
  pass.
- **Done in session 116** (option A). Every clause held: `scripts/difftest.sh
  testdata/diff/rgtest-json.sh` prints `10 passed, 0 failed` with `notutf8` before `notutf8_file`;
  `later-nonutf8.sh` prints `457 passed, 0 failed` (232 + 225 new, 215 of them in the section
  "P11.15d", every one run on rg first; the plan asked for 15 more and 45 in all); TESTING.md's
  table reads `json.rs` 9 / 8 / 0 / 1 (that is, 8 ported, 0 waiting, 1 not applicable) and the
  P11.15 track leaves nothing on the waiting list (the two tests of `feature.rs` that remain wait
  for P11.14b, the other track); D-008's "known divergence" is struck out and its "still a
  divergence" bullet is replaced by what P11.15d did; SCOPE.md's row says done; the four commands
  pass (see PROGRESS.md session 116 for the counts; `scripts/difftest.sh` prints `2473 passed, 0
  failed`). Differences from the text above:
  - `Walkdir.lean` lists every directory with `Os.IO.readDirEntries` and takes the types from
    `d_type`; `Os.IO` gained `readDirEntries`, `parseDirEntries`, `resolveEntries`, `currentDirOs`
    and the pure `Os.cmp`; the shim reports kind 4 for `DT_UNKNOWN` and Lean `lstat`s that entry,
    so a failure is the error of that entry (walkdir's behaviour; the limit of D-030 is gone and
    the C no longer calls `fstatat`). `Globset.lean`, `Ignore/IO/Dir.lean` and the `realPath`s of
    `Ignore/IO/Walk.lean` were done by P11.15c (it moved their wiring there); this task did not
    touch `Globset.lean` or `Ignore/IO/Dir.lean`.
  - Not in the plan's list and edited: `Ignore/IO/Gitignore.lean` and `Ignore/Gitignore.lean` (the
    environment and git-configuration paths: `HOME`, `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`,
    `GIT_CONFIG_SYSTEM`, read through `getEnvOs`; the config files and the `core.excludesFile`
    check through `Os.IO`; `expand_tilde`'s lossy home; the brief of this task asked for them),
    and `currentDirOs` replacing `IO.currentDir` in `HiArgs.currentDir`, `WalkConfig.build` and
    `Gitignore.global`: a probe found that a working directory with such a name and a global
    gitignore, with an absolute path given, listed files rg ignored (the case file has it), and
    `SortMode.supported` reading `/proc/self/exe` (`Core/Flags/LowArgs.lean`: `IO.appPath` made
    `--sort modified` fail for a binary at a path that is not UTF-8), and `Ignore/Dir.lean`
    (`firstLine`, the `gitdir:` and `commondir` lines of a linked worktree, which are paths). The
    `Os.lean`/`Os/IO.lean`/`c/leangrep_os.c` edits are the listing and the sort. D-030 lists all
    of it.

- **P11.16 Reverse Thompson compiler: moved to P14.1 (session 80, A-12).** It was P3.6b
  before (A-9). Phase 14 has the task, with a full description and a second task, P14.2. Done.

### Parallelism (P11.14 and P11.15)

```
P11.14a ──► P11.14b
Q-16 ──► P11.15a ──► P11.15b ──► P11.15c ──► P11.15d      (A or B)
Q-16 ──► P11.15a                                          (C: the only task)
```

| Task | Depends on (why) | Files only it edits | Shared files it edits |
|---|---|---|---|
| P11.14a | P9.5, done | `scripts/fetch-reference.sh`, `tools/oracle/` (`Cargo.toml`, `Cargo.lock`, `src/main.rs`), `scripts/gen-golden.sh`, `scripts/utf16-corpus.py` (new), `testdata/golden/utf16.jsonl` (new), `Leangrep/EncodingRs.lean`, `Leangrep/EncodingRs/` (new), `Tests/EncodingRs.lean` (new) | `Tests/Main.lean`, `Leangrep.lean`, CLAUDE.md (crate table row) |
| P11.14b | P11.14a (the decoder, the oracle subcommand) | `Leangrep/EncodingRsIo.lean` (new), `Tests/EncodingRsIo.lean` (new), `Leangrep/Searcher.lean`, `Leangrep/Searcher/Searcher.lean`, `Tests/SearcherMod.lean`, `testdata/diff/later-utf16.sh` (new), `rgtest-feature.sh`, and P11.14a's oracle, corpus and golden files | `Tests/Main.lean`, `Leangrep.lean`, CLAUDE.md (crate table row) |
| P11.15a | Q-16 | `Leangrep/Os.lean` (new), `Leangrep/Os/IO.lean` (new), `Tests/Os.lean` (new), `Main.lean`, `Core/Flags/Defs.lean`, `Core/Flags/HiArgs.lean`, `Core/Flags/LowArgs.lean`, `Core/Flags/Config.lean`, `Tests/Flags.lean`, `Tests/FlagsConfig.lean`, `testdata/diff/later-nonutf8.sh` (new) | `Tests/Main.lean`, `Leangrep.lean` |
| P11.15b | P11.15a, Q-16 = A or B | `Leangrep/Os/IO.lean`, `Tests/Os.lean`; under A also `c/leangrep_os.c` (new), `lakefile.toml` → `lakefile.lean`, `scripts/lint.sh` | CLAUDE.md (build facts, layout) |
| P11.15c | P11.15b | `Leangrep/Searcher/IO.lean`, `Walkdir.lean`, `Ignore/IO/Walk.lean`, `Cli/Pattern.lean`, `Core/Flags/Config.lean`, `Printer/Util.lean`, `Printer/Jsont.lean`, `rgtest-regression.sh`, `later-nonutf8.sh` | none in code |
| P11.15d | P11.15c | `Walkdir.lean`, `Ignore/IO/Walk.lean`, `Ignore/IO/Dir.lean`, `Globset.lean`, `Core/Flags/HiArgs.lean`, `rgtest-json.sh`, `later-nonutf8.sh` | none in code |

Every task also edits `PLAN.md` (its own `[ ]` and a note under its own task), `PROGRESS.md`,
`TESTING.md` and `PORT_MAP.md`; all of these are shared.

"Files only it edits" means no task of the other track edits them. Tasks of one track do share
files (P11.15a and P11.15b `Os/IO.lean` and `Tests/Os.lean`; P11.15a, P11.15c and P11.15d
`later-nonutf8.sh`, `Config.lean` or `HiArgs.lean`; P11.15c and P11.15d `Walkdir.lean` and
`Ignore/IO/Walk.lean`), which is why a track runs in order.

- **May run at the same time, each in its own worktree:** the P11.14 track and the P11.15
  track. Within a track the tasks run in order. No Lean module is edited by both tracks:
  P11.14b edits `Leangrep/Searcher.lean`, P11.15c `Leangrep/Searcher/IO.lean`. The P11.14
  track can start now; the P11.15 track starts when Q-16 is answered.
- **Order constraints across the tracks:** none in code. If P11.15b (option A) is merged
  first, the P11.14 worktree builds with `lakefile.lean` after its next merge from `main`;
  nothing in P11.14 touches the lakefile.
- **How to keep the merges mechanical** (the rules of "Parallelism (P11.9a to P11.13)" hold;
  these are the additions):
  - `Tests/Main.lean`, `Leangrep.lean`: new lines of their own at the end of the lists.
    Conflict: keep both.
  - CLAUDE.md's crate table: P11.14a and P11.14b add their rows after `walkdir`'s; P11.15
    adds no row (`Leangrep.Os` is not a Rust crate: its module headers say what it is).
    Conflict: keep both.
  - DECISIONS.md: numbers are reserved per track, so that a merge never renumbers a decision
    that module headers cite: D-029 for the P11.14 track, D-030 for the P11.15 track (one
    decision per track; a later task of the track adds bullets to it). A track that needs none
    leaves its number unused, and the last merge writes `D-0nn: reserved for P11.1x, not
    needed` in its place. A-18 is the user's answer to Q-16 (P11.15 track only).
  - PROGRESS.md: each entry takes the next session number in its worktree; on a conflict keep
    both entries in merge order and renumber the later one (its heading and its PLAN note), as
    in session 109's merge. The entry lists its deltas to TESTING.md's status table and its
    PORT_MAP.md rows.
  - TESTING.md: the status table: apply each side's delta to the base (P11.14b: `feature.rs`;
    P11.15c: `regression.rs`; P11.15d: `json.rs`). Names leaving the waiting list, new
    planned files and suites: keep both sides.
  - PORT_MAP.md: P11.14 edits the new encoding section and the `searcher/mod.rs` and
    `feature.rs` rows; P11.15 edits every other row it touches. `searcher/mod.rs` is the one
    row both may touch (P11.15c changes `Searcher/IO.lean`): P11.15c leaves it alone and puts
    its note in its PROGRESS.md entry; whoever merges second adds it.
  - SCOPE.md: P11.14b its UTF-16 row, P11.15 its file-name row. README.md: whoever merges
    last.

### P11.17 and P11.18: the user's answers of session 129 (A-20)

Written in session 129 from DECISIONS.md A-20 (Q-11 and Q-15). Each is one session; neither
needs the other or Phase 12. In file order they stand before Phase 12's remaining tasks.

### P11.17 `[x]` `--hyperlink-format` with an empty value or `none`

The flag is skip tier and rejected whatever its value. A-20: accept the two values that turn
hyperlinks off, the only state the port has.

- Rust: `printer/src/hyperlink/mod.rs` (`HyperlinkFormat::from_str`: an alias is looked up
  first, `none`'s format is empty, and an empty format is valid and `is_empty`) and
  `hyperlink/aliases.rs` (`none`, case sensitive). `core/flags/defs.rs` `HyperlinkFormat`.
- Port: `Core/Flags/Defs.lean`'s `hyperlinkFormat` (now an `update` that does nothing) and
  the skip-tier rejection: an empty value or `none` is accepted and changes nothing; any
  other value is rejected as before (exit 2, the skip-tier message). Seen on rg 15.2.0
  (session 129): `--hyperlink-format=` and `--hyperlink-format=none` print exactly as without
  the flag and exit 0; `None` is rg's parse error (exit 2), and so is the port's rejection.
  `default` and the other aliases stay rejected (A-20 names only the empty value and `none`).
  `--hostname-bin` stays skip tier.
- Tests: rgtest `r428_color_context_path` with its `--hyperlink-format=` (TESTING.md's "not
  applicable" row goes; `testdata/diff/later-color.sh`'s variant without the flag stays);
  cases for `=`, `none`, `--hyperlink-format none` (separate value), with `--color always`
  and `--vimgrep`, and in a configuration file; one case each for `None` and `default`
  (both exit 2).
- Done when: those cases pass in `scripts/difftest.sh`; SCOPE.md's row says what is accepted
  (A-20 already added the sentence); TESTING.md updated.
- Session 131: done. rg 15.2.0 accepts `default` (exit 0; output as without the flag unless
  colour is on and a path is printed, which is then a hyperlink), so "`default` exits 2" holds for the port only: that case is a row of TESTING.md's
  known divergences, not a difftest case. `None` is in `later-color.sh` (exit 2 both).

### P11.18 `[x]` A logging facade below the crates (PR-5 option A)

P11.12 ported the `core` crate's `--debug` and `--trace` lines only (D-027). A-20 accepts
PR-5 option A: a small facade module below every crate, so the IO modules of other crates log
too. The pure core still logs nothing (D-005).

- Port: a module under an `IO/` directory (PR-5 suggests `Leangrep/Log/IO.lean`; CLAUDE.md's
  crate table gains a row) holding the level (`IO.Ref`) and `debug`/`trace` with Rust's
  target, file and line; `Core/Logger.lean` sets the level and the format through it, and the
  `core` lines keep their text. New call sites, with Rust's text and at Rust's places:
  `ignore/src/walk.rs` (`skip_filesize`, `should_skip_entry`: `:1998`, `:2011`, `:2014`, the
  reasons a file is skipped), `ignore/src/gitignore.rs:409`, grep-cli's `is_readable_stdin`
  (`cli/src/lib.rs:184-245`), `searcher/src/searcher/mod.rs:697` and `:711`. Read each line
  in `reference/` first; where the Rust call is in code the port keeps pure, log from its IO
  caller and say so in the module header.
- Tests: a check of each new line's text and level against rg 15.2.0 on a fixture (an ignored
  file, a file over `--max-filesize`, a gitignore with an invalid glob, stdin), in the
  test style P11.12 used for `core`'s lines; the difftests' empty-stderr checks unchanged.
- Done when: those tests pass; D-027 amended; PROGRESS.md's notes on the dropped log lines
  updated.
- Session 132: done. Also `mod.rs:702` (the line after `:697`, same branch). Tests in suite
  `flags-parse` (`test_facade_log_lines`, `test_stdin_log_line`); the stdin probe runs the test
  driver again with `LEANGREP_TEST_STDIN_LOG` set (`Tests/Main.lean`).

---

## Phase 12R: review follow-up

Each subtask below addresses one finding from the review of `e88ffef`. Start with the two
harness fixes so later sessions can rely on a passing differential test. P12R.2a adds the
live-pipe test that P12R.2b, P12R.2c and P12R.2d reuse. P12R.3 through P12R.6b each
address a separate code path or documentation change and have no dependency on the pipe work.

Use rg 15.2.0 with `-j1 --no-mmap` as the CLI oracle. Run timing-sensitive cases against
each binary separately. Synchronize on input written, output received or process exit,
with a bounded timeout and cleanup of children and descriptors on failure.

### P12R.1a `[x]` Resolve differential-test executables before entering a fixture

- In `scripts/difftest.sh`, resolve `RG` and `LEANGREP` once from the invocation directory.
  Use those paths for the version check and all launches, including `t_in` and pipe cases.
  Make a failed launch a harness error, even when both commands produce the same shell status.
- **Done when** a harness regression runs a positive search with both overrides set to
  relative symlinks and verifies the expected match actually ran. Exercise the relative
  oracle path documented in TESTING.md. A missing executable or an executable with a
  missing interpreter exits 2 at the harness level and cannot count as a pass. A search
  that launches successfully and returns rg's normal error status 2 still compares normally.

### P12R.1b `[x]` Stop the differential suite on failed fixture setup

- Extend the harness regressions in P12R.1a. Check failures in temporary directory creation,
  fixture copying, `_gitignore` renames, `.git` creation, `scratch`, `file` and `filef`.
  Propagate the failing operation and path from sourced cases to the harness.
- **Done when** a case containing `scratch`, `file a plain`, `file a/b child` and then
  `t needle a/b` exits 2 at the failed setup and never runs the search. Cover a failed fixture
  copy or rename as well. Valid fixtures and an actual output mismatch still produce their
  usual suite exit codes of 0 and 1 respectively.
- Session 134: done. Checks in `scripts/difftest-selftest.sh` (17 in all, 10 new).

### P12R.2a `[x]` Let a quiet stdin search finish while the producer is still open

- In `Leangrep/Searcher/IO.lean`, make the stdin refill return bytes as soon as the kernel
  supplies them. Keep the shared read-ahead buffer for repeated `-` arguments and the BOM
  probe used by the decoder. Keep one owner of the descriptor's buffered bytes. If a syscall
  is needed, put the short-read operation in the existing Linux OS shim and record its
  extension to D-030. Handle interrupted reads, EOF and the sanitized closed-stdin case.
- Add a live-pipe regression alongside the CLI differential cases. Integrate it into the
  regular test run so later sessions can exercise the same producer/consumer sequence.
- **Done when** writing and flushing `hit\n` to `-q hit -` yields exit 0 and empty output
  before the producer closes. Also compare no match at EOF, a BOM split across writes,
  and repeated stdin arguments against rg. Run the existing binary-offset and closed-fd cases.
- Session 135: done. Shim function `read` (D-030), `Os.IO.readStdin`; the harness's `t_live`
  and case file `testdata/diff/core-stdin-live.sh` (13 cases); 5 self-test checks.

### P12R.2b `[x]` Select a named FIFO on stdin as the implicit haystack

- Follow `ripgrep/crates/cli/src/lib.rs::is_readable_stdin` in `Leangrep/Cli.lean`. Check the
  actual descriptor type for a regular file, FIFO or socket after the terminal and closed-fd
  checks. Expose the needed metadata via `Leangrep/Os/IO.lean` and its C shim. Record the
  replacement of the D-014 stdin heuristic and the corresponding D-030 interface.
- **Done when** a directory containing file `f` with `dir foo\n` and a FIFO supplying
  `stdin foo\n` gives exactly `stdin foo\n`, exit 0, for `BIN foo <fifo`. Check a regular
  file, anonymous pipe, socket, terminal, `/dev/null` and closed stdin against rg as well.
  Reuse P12R.2a's process handling for inputs that require a live peer.
- Session 136: done. Shim function `fd_kind`, `Os.IO.stdinKind`; harness `t_fifo`, `t_socket`,
  `t_tty`; 17 cases appended to `testdata/diff/core-stdin-live.sh` (30 in all); 1 self-test check.

### P12R.2c `[x]` Emit line-buffered search output at printer events

- Use the IO sink wrapper described in D-005 at `Core/Search.lean::SearchWorker.searchWith`.
  Drain completed printer output to `Cli.StandardStream` as events occur, including finish.
  Preserve printer state across drains, including headings, separators, colour and byte
  counters. Route write failures through the existing broken-pipe and other output-error paths.
- **Done when** P12R.2a's live producer sends a matching line followed by 300 KB of
  nonmatching lines, keeps the pipe open, and the test receives the matching line from
  `--line-buffered hit -` before closing stdin. Compare final output with rg and exercise
  context, multiple files, timed JSON/stats, block buffering, a closed consumer and `/dev/full`.
- Session 137: done. `Core.DrainSink` in `Core/Search.lean`; harness mode `t_live early`; 5 early
  cases and 3 block-buffered cases appended to `core-stdin-live.sh` (39 in all); 3 self-test checks.

### P12R.2d `[x]` Validate each pattern line as it arrives

- Follow `ripgrep/crates/cli/src/pattern.rs::patterns_from_reader` in `Leangrep/Cli/Pattern.lean`.
  Share byte-line parsing between `-f -` and `-f PATH`. Validate each complete line, retain
  the unfinished bytes across short reads and process a final unterminated line at EOF.
  Reuse P12R.2a's short-read handling where needed, including for a named pattern FIFO.
- **Done when** a producer writes bytes `FF 0A` and stays open, and `BIN -f - hay` reports
  the line-1 pattern error and exits 2 before EOF, like rg. Repeat with `-f fifo`. Check
  valid multibyte UTF-8 and CRLF split across writes, blank lines, and a valid final line
  without a newline in the `cli-pattern` suite.
- Session 138: done. `Cli.PatternReader` (`feed`, `finish`), shim use `Os.IO.withReadFd`; suite
  `cli-pattern` test `split_reads`; 15 cases appended to `core-stdin-live.sh` (54 in all). `-f PATH`
  on a live peer is tested as `-f /dev/stdin` on the held-open pipe (the harness has no
  held-open named FIFO).

### P12R.3 `[x]` Honor the logical haystack start in reverse DFA searches

- In `Leangrep/RegexAutomata/Dfa/Search.lean`, compare the span start with
  `Input.haystackStart` in `eoiRev`. At the logical boundary take the end-of-input transition
  and report the absolute offset of that boundary. Inside the window, use the preceding
  byte. Check that reverse acceleration also respects the search range. Update the window
  contract in `Util/Search.lean` to describe the supported DFA behavior.
- **Done when** `automata-dfa` tests a reverse DFA for `\Aabc` on `xabc` with search start
  and logical start both 1. It must report offset 1, corresponding to offset 0 on a copied
  `abc`. The same range with logical start 0 must miss. Compare dense and sparse searches
  with copied slices for empty windows, interior starts, word boundaries and accelerated states.
- Session 139: done. `eoiRev` and `Accel.findRev` (new `lo` argument) in `Dfa/Search.lean` and
  `Dfa/Accel.lean`; test `reverseWindow` in `automata-dfa`.

### P12R.4 `[x]` Recognize hard links to the file receiving stdout

- Follow `ripgrep/crates/ignore/src/walk.rs` (`stdout_handle`, `path_equals`) in
  `Leangrep/Ignore/IO/Walk.lean`. Capture the identity of regular-file stdout from its
  descriptor once. Compare device and inode for walked candidates using OS-string paths.
  Keep the explicit-root rule and rg's treatment of dangling links and metadata errors.
  Record the change to the D-014 stdout heuristic and the shim interface in D-030.
- **Done when** each binary starts with its own fresh directory containing `out` with
  `hit\n` and a hard link `alias`. Running `BIN -l hit . >>out` exits 1 with no diagnostic
  and `out` still contains exactly `hit\n`. A distinct matching file is still listed.
  Run the existing redirected-stdout, symlink and non-UTF-8 path cases.
- Session 140: done. `Os.IO.fileId`/`stdoutStat`, shim `fd_stat`; `stdoutHandle`, `pathEquals` in
  `Ignore/IO/Walk.lean`; `t_append` in `scripts/difftest.sh`; cases at the end of `core-walk.sh`.

### P12R.5 `[x]` Document the Unicode-version difference for smart case and type names

- Extend TESTING.md's known-divergences table under D-023. In `-S`, U+A7CE affects
  grep-regex's uppercase check. In `--type-add`, it affects ignore's alphanumeric check.
  Record the oracle build used for the examples since Rust's predicates follow its toolchain.
- **Done when** the documented commands reproduce both differences on the reviewed oracle.
  Searching `꟎A\n` for `-S '꟎a'` gives rg exit 1 and leangrep exit 0 with the line printed.
  With `--type-add '꟎:*.x' --type-list`, rg lists the new type and exits 0, and leangrep
  reports an invalid definition and exits 2. Keep D-023's Unicode 16 table choice.
- Session 141: done. Documentation only: two rows and a bullet in TESTING.md's known divergences,
  an amendment to D-023.

### P12R.6a `[x]` Defer enumeration of unsorted directories until descent

- In `Leangrep/Walkdir.lean`, give `IntoIter` a pending directory that `skipCurrentDir` can
  discard before `Os.IO.readDirEntries` enumerates its children. Follow walkdir 2.5.0's
  `IntoIter::push` for sorted traversal, depth limits, read errors and symlink-loop handling.
  Keep the ignore matcher's directory entry and exit events paired.
- **Done when** a test or syscall trace shows that an unsorted `--files .` skips the children
  of a hidden directory and of a directory excluded by an ignore rule. Exercise a visible
  sibling, sorted traversal and `-L` with the `walkdir` suite and differential cases. Record
  before/after medians on the review fixture with one visible file and 12,000 hidden-directory
  entries, checking the same file list against rg each time.
- Session 142: done. `DirList.pending` in `Walkdir.lean`; `skip_current_dir_no_read` test; 12 differential
  cases in `core-walk.sh`; 24 `getdents64` calls became 2 on the review fixture (PROGRESS.md session 142).

### P12R.6b `[x]` Pass byte lengths to the printer's column-limit check

- Change `exceedsMaxColumns` in `Leangrep/Printer/Standard.lean` to take a byte count. Pass
  `size` for an existing byte array and `end - start` for a range. Use the same trimmed or
  terminated span each caller currently measures.
- **Done when** the three multiline paths (only-matching, per-match and standard) perform
  the column check without extracting a byte array. Verify the generated C or an allocation
  profile. Compare output with rg for `-U` with the default limit, at and just over `-M`,
  and with `--max-columns-preview`, including a multibyte line. Run `printer-standard`.
- Session 143: done. `exceedsMaxColumns` takes a `Nat`; 27 differential cases in `later-multiline.sh`; generated C shows `lean_nat_sub` and no extract before the check.

---

## Phase 12: performance

P12.1 established the baseline (PROGRESS.md session 118). Session 119 re-read the saved
profiles, exercised workloads the original matrix missed, and revised the checks. The user
approved the revised criteria and the haystack-window prototype (DECISIONS.md A-19, PR-7
and PR-8).

- **P12.1 `[x]` Measure.** A benchmark script comparing wall time with rg on a fixed corpus
  (for example `reference/`), and a profile. Record the baseline in PROGRESS.md and write the
  following tasks from what the profile shows.
  - **Done in session 118.** `scripts/bench.sh`: 27 cases shaped like ripgrep's own
    benchsuite, on a tree of 746 files (15.7 MB searched) made from `reference/` and on one
    15.6 MB file. Stdout and exit status agreed on every case. Baseline search ratios range
    from 60x for `one_every_line` to 2,332x for `one_invert` (172.6 s). `--files` took
    10–11x and compile-only cases 4–6x. These are warm-cache wall times with 1 ms reporting
    resolution. CPU profiles use gperftools and the matching optimized binary.
  - **What the profiles show** (10 search cases, the walk twice, two compile cases, and the
    printers on a 2 MB slice), in the order the tasks below follow:
    1. **The printers copy their output once per sink call.** Quadratic in one file's output:
       `one_invert` (`-n -v`, 15 MB printed) takes 172.6 s. On a 2 MB slice, 58% of the
       samples of `-n -v` and 71.5% of `--json -v` are `lean_copy_sarray` under
       `StandardSink.withWriter` and `JSON.writeMessage`; 4 times the input costs 7.4 and
       9.5 times the time (`-c -v`, which prints little, 4.0). P12.2.
    2. **The PikeVM dominates the ordinary search cases.** `PikeVM.searchImp` accounts for
       97–99.7% of their samples, including 99.2% for `one_literal` and 97.9% for
       `tree_no_literal`. The ordinary literal cases scan at about 2.8 MB/s, and patterns
       with more live states cost more (`tree_no_literal` 11.2 s, `tree_alternates_casei`
       12.4 s). P12.4 to P12.6 add ways to skip input.
    3. **Allocation and reference counting account for about 45% of ordinary search samples**
       (`lean_alloc_small_object_core`, `mi_free`, `lean_dec_ref_cold`,
       `lean_free_object`, `mi_malloc`). Attributed in `one_literal`:
       the epsilon closure 32% of them, `nexts` 25%, `SlotTable.setForState` 8%, the
       `extract` of `forState` 5%, `SparseSet.iter` 5%, the `Array.replicate` made at every
       position 4%. Not on the candidate list. P12.3.
    4. **`-w` adds 1.6 to 1.7 s**: the Unicode word-boundary looks evaluated at every position
       (`isWordStartHalfUnicode` 18% of `tree_word`, with its table search and UTF-8 decoding).
       Rust avoids them on most lines through grep-regex's inner literals. P12.6.
    5. **Dense matching changes the cost.** `one_dense` matches only 1.3% of the lines.
       In `one_every_line` (1.83 s against 0.030 s), only 33.2% of samples are under
       `PikeVM.searchImp`. The byte-slice copy accounts for 387 of 1,844 samples in
       `findByLineFast` (21.0%). Cache creation accounts for 3.5%. The 4 MiB dense
       multiline count spends 67.8% of its samples in byte-array copying (session 119,
       P12.8, PR-8).
    6. **Walk and compile captures need more samples.** `tree_files` is 0.09 s versus 0.009 s.
       Its profile has 84 samples, 60 under `PikeVM.searchImp`, mostly in gitignore matching.
       `start_unicode` takes about 60 ms versus 10 ms, and its 55 samples implicate NFA
       compilation. The parent-matcher cache is untested by the one-root corpus. P12.8.
- **Candidates of session 0**, in the order they were expected to pay off (kept as written;
  the tasks below and P12.8 say what the profile made of each):
  1. Literal extraction and prefilters: `regex-syntax/src/hir/literal.rs`,
     `regex-automata/src/util/prefilter/`, and `crates/regex/src/literal.rs` (skip lines that
     cannot match).
  2. `memmem` with Two-Way; then `@[extern]` for `Leangrep/Memchr.lean` under the FFI policy.
  3. The bounded backtracker for short haystacks.
  4. globset's literal, extension, prefix and suffix strategies.
  5. A lazy DFA.
  6. The full DFA inside `meta` (`meta/wrappers.rs`, `DFA` and `ReverseDFA`), once Phase 16
     is done. rg allows it more than the survey assumed: `crates/regex/src/config.rs:253-254`
     sets `dfa_size_limit` to 1 MiB and `dfa_state_limit` to 1,000 NFA states (the crate's
     defaults are far smaller). The `Core` strategy falls back to the other engines when a
     DFA gives up, so the results should be the PikeVM's; read `wrappers.rs` and
     `strategy.rs` before relying on that (D-006 was wrong once about such a claim). It
     needs `meta/stopat.rs`.
- Not for speed, but it needs the same pieces: rg's match bounds (D-022). Matching them means
  porting `meta`'s `ReverseSuffix` strategy: the suffix literals of candidate 1 with the
  prefilter's `is_fast` verdict, a reverse search on P14.1's reverse NFA (through a DFA of
  Phase 16, or the lazy DFA), and Rust's fallback conditions (`meta/limited.rs`, a lazy DFA
  that gives up). When it is done, remove its rows from TESTING.md "Known divergences" and
  add their commands to a case file. (The `\pL{2448}` divergence, once listed here, goes
  with P14.2.)
- Every implementation task keeps all suites passing and checks the optimized path against the
  behavior it replaces. Follow the API and decision proposal rules in CLAUDE.md.
- Record before/after results in PROGRESS.md with the binary revision, corpus, run count, output
  verdict and relevant Performance notes. Use `scripts/bench.sh -n 3 -t 300` for timed acceptance
  against the original binary or an immediately preceding baseline, with the same inputs and
  output destination. Keep unprofiled timing separate from profiling. Report total samples and
  CPU cost as well as fractions. Use a fresh profile with its matching binary for attributions.
  Repeat or batch short cases before ranking their hot functions. A timeout, profiler error or
  output mismatch leaves the measurement incomplete.

### P12.2 `[x]` Printers: append without copying the output so far

Finding 1 of P12.1. `StandardSink.withWriter` runs an action built from the same sink that
owns the writer. `JSONSink` writes through record updates that keep the original JSON printer
live. Both can copy the accumulated output on the first append of each event.

- Give the write exclusive ownership of the accumulated bytes. In Standard, detach the
  writer before constructing `StandardImpl` or pass the implementation only the fields it
  reads. Detaching inside `withWriter` after its action has captured the old sink can keep
  the alias alive. In JSON, thread the writer through begin, match, context and end.
  Check the generated code or an instrumented run at the first append of an event. Preserve
  writer colour, byte counts and stats, including JSON's count taken before the end message.
  Check Summary's finish and Standard's context, separator and binary-message paths.
- Files: `Leangrep/Printer/Standard.lean`, `Leangrep/Printer/Json.lean`, and
  `Leangrep/Printer/Summary.lean` if it shows the same copy. Remove the two `ponytail:`
  markers for this issue.
- Done when: `one_invert` prints `ok` in under 20 s (172.6 s at P12.1). On the first
  2,000,000 and 8,000,000 bytes of `one.txt`, `-n -v zzzzqqqq` and `--json -v zzzzqqqq`
  each take at most 5x as long on the larger file, with the same output destination
  for both sizes. Verify output separately, using the timed difftest normalizer for JSON.
  Profiles or counters show that event-boundary copies of accumulated output are gone.
  The scaling check covers writer growth. Record peak RSS
  because D-005 buffers each file's output. Printer suites and difftests pass, including
  colour, context, binary messages, replacement and stats.
- **Done in session 120** (2026-11-20; PROGRESS.md has the numbers). A second cause, which the
  text above misses, was in the searcher: `Searcher/Core.lean`'s `callSink` and `finish` kept
  the core, and so the sink, live while the sink method ran, so every printer's output was
  shared at every event. `callSink` now takes the core apart first; with only that fixed, JSON
  was already linear, so its writer is not threaded (its in-place `{ self with json := ... }`
  is enough). `withWriter` takes the writer out before it builds the `StandardImpl`. Summary is
  unchanged (it writes once per file). `one_invert` 179.8 s before and 6.2 s after
  (`bench.sh -n 3 -t 300`, both `ok`); the 8 MB / 2 MB ratios are 4.3 (`-n -v`) and 4.5
  (`--json -v`); outputs agree with rg (JSON normalised); `lean_copy_sarray` is 0.2% of
  `one_invert`'s profile, so the original line (under 2%) holds too.

### P12.3 `[x]` PikeVM: reuse storage in the per-byte loop

Finding 3 of P12.1 and PROGRESS.md's PikeVM slot-copy note. In the reference
`nfa/thompson/pikevm.rs`, `search_imp` gives the start closure an `all_absent` row, `next`
passes the current state's slot slice, and the closure restores temporary slot changes
through its stack. In Lean, `forState` and `SparseSet.iter` extract arrays, `setForState`
builds a `List.range`, and the start closure allocates a fresh all-absent array.

- Reuse the closure stack, a cleared start row and scratch space for copying state slots.
  Traverse the occupied prefix of `SparseSet.dense` in insertion order. Check generated C
  for boxing, tuple allocation and shared-array copies before choosing the internal slot
  representation. Preserve first-visit priority, slot restoration (including unset slots)
  and cache correctness across searches with different slot widths. Use today's `Captures`
  and `Input` at the boundary. File changes belong in `Nfa/Thompson/PikeVM.lean` and
  `Util/SparseSet.lean` under `Leangrep/RegexAutomata/`.
- Done when: `one_literal` and `tree_no_literal` are each at least 1.3x faster than at
  P12.1 (5.311 s and 11.171 s). Use precompiled patterns and reused caches to show that
  allocations in the established scan loop do not grow with the length of no-match
  input, including a pattern that runs capture transitions. Report allocation/RC CPU
  samples per MiB and their share on the CLI workloads. The old 25% share is a diagnostic.
  The regex and automata suites and difftests pass. Check reused-cache searches against
  fresh caches on capture restoration, anchored spans and UTF-8 empty matches.
- **Done in session 122** (2026-11-20; PROGRESS.md has the numbers). A search takes the
  cache apart into one flat `SearchState` that every helper takes and gives back; slots
  and the closure's stack frames are numbers; the start closure reads `next`'s
  always-absent slots; the stack keeps its room. `one_literal` 5.252 s to 1.303 s and
  `tree_no_literal` 10.891 s to 2.941 s (`bench.sh -n 3 -t 300` against HEAD built before,
  all `ok`): 4.1x and 3.8x the P12.1 times. Allocation and RC samples (P12.1's five
  symbols) went from 43.8% to 0.1% of `one_literal` (160 to 0.1 per MiB) and from 41.6% to
  1.2% of `tree_no_literal` (303 to 2.4 per MiB). `automata-nfa`'s `pikevmAllocs` counts
  9 or 10 objects per search on a used cache for 1,000 and 16,000 bytes alike (48,042 and
  768,042 before) on seven patterns, with capture transitions among them, two of them
  matching at every position. It also checks
  that the cache's arrays keep their addresses, since Lean's counter does not see arrays.
  The regex suite's new engine `pikevm-reused` checks used caches against new ones.

### P12.4a `[x]` Literal extraction A: `Literal`, `Seq`, `rank`

Candidate 1, first half. Port `regex-syntax-0.8.11/src/hir/literal.rs` lines 669 to 2322
(`Seq`, `Literal`, `PreferenceTrie`) and `src/rank.rs` to `Leangrep/RegexSyntax/Hir/Literal.lean`
and `Leangrep/RegexSyntax/Rank.lean`. A 256-element table fits under D-007.

- Preserve the ordered sequence and exact/inexact markers. An infinite sequence, a finite
  empty sequence and a sequence containing an exact empty-string literal have different
  meanings. Check cross-product order, preference minimization with shared prefixes and
  suffixes, and truncation that makes a literal inexact.
- Done when: `lake test -- syntax-literal` passes with at least 60 checks and no skips.
  Port the `Seq` and `Literal` executable doc examples and the `optimize` cases that build
  sequences by hand. Check all 256 rank entries against the reference. List the entry points
  used by P12.4b, `util/prefilter`, `meta/strategy.rs` and grep-regex's `literal.rs` in the
  module header.
- **Done in session 123** (2026-11-21). `syntax-literal`: 347 passed, 0 failed, 0 skipped:
  the `Seq` doc examples, the `optimize` test, 43 further cases (39 with expected values the
  reference crate printed), and all 256 ranks against `testdata/golden/rank.jsonl` (new
  oracle subcommand `rank`). Operations return the new sequence; the drain of `other` is not
  modelled, since no caller reads it (module header).

### P12.4b `[x]` Literal extraction B: the `Extractor`

Candidate 1, second half. Port `Extractor` and `ExtractKind` (`hir/literal.rs` lines 1 to
668) and its 16 tests, including `holmes` and `holmes_alt`. Needs P12.4a. Preserve the class,
repetition, literal-length and total limits, including when estimating cross-products.
Check nullable branches, assertions, Unicode and raw byte classes. An exact extracted
literal can still require the engine to check assertions.

- Golden data (D-012). `tools/oracle` dumps each translated syntax-corpus HIR's default
  prefix and suffix sequences before and after preference optimization to
  `testdata/golden/literal.jsonl`. Carry the corpus's translation flags through to the
  HIR. Record infinite vs finite and the ordered byte arrays and exactness bits
  structurally. Document the format in TESTING.md section 3.
- Done when: `lake test -- syntax-literal` passes all 16 named Rust tests and compares
  every golden record with no skips. The named tests exercise nondefault extraction budgets.
- **Done in session 124** (2026-11-21). `Extractor` and `ExtractKind` at the end of
  `Hir/Literal.lean`. `syntax-literal`: 11,753 passed, 0 failed, 0 skipped: the 15 other
  named tests (`optimize` was ported in P12.4a), three edges the reference printed, and all
  11,239 records of `testdata/golden/literal.jsonl` (new oracle subcommand `literal`).


### P12.5 `[x]` Prefilters, `meta`'s `Pre` strategy, the PikeVM's prefilter

Needs P12.4b. Use `util/prefilter/mod.rs`, `memchr.rs`, `memmem.rs`, `byteset.rs`,
`meta/strategy.rs` and `nfa/thompson/pikevm.rs` as the reference.

- Implement bounded, absolute-offset `find` and `prefix`, the needle length and the
  speed flag. Follow the reference's prefix/suffix union and ordering rules for
  `MatchKind::All` and `LeftmostFirst`. Reject an empty needle set and a set containing
  an empty needle. Support one nonempty literal, two or three single bytes, and the
  scalar byte set for larger single-byte sets (`is_fast = false`). In Rust `ByteSet::new`
  is feature-gated alongside Teddy and Aho-Corasick. Here enable the scalar byte set
  separately. Multiple needles with any length greater than one still fall through.
- `strategyNew` respects `autoPrefilter`, the always-start-anchored guard and Rust's
  `Pre::from_prefixes` restrictions (one pattern, exact literals, no explicit captures
  or assertions, leftmost-first). Represent `Pre` and `Core` as strategies. `Pre` can
  bypass both NFA builds and the PikeVM cache. It still supplies group-0 spans and
  the correct anchored prefix result. `Pre::from_alternation_literals` depends on
  Aho-Corasick and remains deferred. `Core` uses the PikeVM prefilter only before
  starting an unanchored match when the active set is empty, as in Rust's `search_imp`.
  Preserve any in-flight match and the original haystack's look-around context.
- Files: `Util/Prefilter.lean`, `Meta/Strategy.lean`, `Meta/Regex.lean` and
  `Nfa/Thompson/PikeVM.lean` under `Leangrep/RegexAutomata/`. Document `autoPrefilter`
  and expose `isAccelerated` for P12.6. Keep the bounded `Memchr` primitives for P12.7.
  Record the new strategies in the amendments planned by D-006 and D-013.
- Verify D-026 with rg first. Extend `later-search.sh` with `--regex-size-limit 0`
  for `foo`, `-F 'f.o'`, `a|b|c`, `[abcd]` and `foo(?:bar)`. Keep small-limit errors
  with look-around, anchoring and explicit captures. Narrow the recorded divergence
  to the shapes still needing Teddy or Aho-Corasick, including `-e foo -e bar`,
  `-i foo` and `[abc][123]`.
- Done when: `automata-prefilter` passes at least 2,000 fixed-seed comparisons
  against `autoPrefilter := false` where both builds succeed. Assert selection of
  `Pre`, prefiltered `Core` and ordinary `Core` so the comparison exercises each.
  Compare full and half matches, slots, captures, `isMatch` and complete iterators.
  Include anchored spans, earliest mode, invalid bytes, UTF-8 boundaries, nullable
  patterns, repeated or overlapping prefixes and multiple pattern IDs. Check
  build-time size-limit behavior separately. The regex and automata suites and
  difftests pass. `one_literal` and `tree_literal` are each at least 10x faster than
  in P12.1 (5.311 s and 5.692 s). Profile a rare literal and an absent one to show
  the scan actually takes the literal path. Record `one_dense` and
  `tree_alternates_casei` as regression controls.
- **Done in session 125** (2026-11-21; PROGRESS.md has the numbers). `Util/Prefilter.lean`
  (`Choice` with memchr, memchr2, memchr3, memmem and the byte set; `prefixes`,
  `suffixes`); `Meta/Strategy.lean`'s `Strategy` is `Pre` or `Core`; the PikeVM's
  `Config.pre` and its skip in `searchLoop`; `Meta.Regex.isAccelerated`.
  `automata-prefilter`: 2,443 passed, 0 failed, 0 skipped, of which 2,400 comparisons
  (632 `Pre`, 732 prefiltered `Core`, 1,036 plain `Core`; a fifth `MatchKind.all`). `one_literal` 0.109 s and
  `tree_literal` 0.230 s (`bench.sh -n 3 -t 300`, both `ok`): 48.7x and 24.7x the P12.1
  times. Profiles of a rare and an absent literal: `Memchr.memmem.find` 73% and 80% of the
  samples, no PikeVM. D-026 narrowed to several needles longer than a byte (Teddy,
  Aho-Corasick); its five shapes are in `later-search.sh`.

### P12.6 `[x]` grep-regex inner literals

Needs P12.4b and P12.5. Port `ripgrep/crates/regex/src/literal.rs` and the
`fast_line_regex` path in `matcher.rs` to `Leangrep/GrepRegex/Literal.lean` and
`Matcher.lean`. Use the configured HIR and the reference's eligibility checks for a
line terminator, acceleration, Unicode word boundaries and literal alternations.
Build the secondary regex with `utf8Empty := false` as Rust does. Check which
strategy the secondary build selects. If it still needs an unaccelerated PikeVM,
measure the extra scan and compile cost before using it on that shape.

- A secondary hit reports a candidate offset. Let the searcher locate the line and
  confirm it with the original regex. Check lone CR, CRLF, unterminated final lines,
  false candidates, invalid UTF-8, invert/context and lines with multiple candidates.
  Also compare the multiline path on a pattern that can consume the line terminator.
- Done when: all 14 named `literal.rs` tests pass in `grep-regex`, along with the
  two assertions of Rust's ignored `candidate_lines` test. Compare `Searcher.searchSlice`
  with the secondary matcher enabled and forced off. Cover the bench patterns and the
  cases above and run difftest. `tree_word`, `one_literal_word` and
  `one_surrounding_words` are each at least 5x faster than at P12.1 (7.265 s,
  7.010 s and 8.358 s). Repeat with the secondary matcher forced off on the same build.
  Show that it reduces confirmation work and wall time for an inner-literal case
  such as `one_surrounding_words`. P12.5 can already skip most bytes for `-w`; keep
  its gains and measure any remaining benefit from the extra scan.
- **Done in session 126** (2026-11-22; PROGRESS.md has the numbers).
  `GrepRegex/Literal.lean` (`InnerLiterals`, grep-regex's own `Extractor`, `TSeq`);
  `RegexMatcher.fastLineRegex` and `findCandidateLine`'s candidate branch. `grep-regex`:
  the 14 `literal.rs` tests, `candidate_lines`, and searches with the regex on and forced
  off. `testdata/diff/later-inner.sh` (29 cases). `one_surrounding_words` 0.168 s (49.8x
  P12.1), 2.114 s off; `tree_word` 0.223 s (32.6x) and `one_literal_word` 0.115 s (61.0x),
  the same off (P12.5's prefilter). `LEANGREP_NO_INNER_LITERALS=1` turns the regex off
  (TESTING.md section 6).

### P12.7 `[x]` memchr and memmem: measure each primitive before changing it

Candidate 2, subject to the FFI policy (DECISIONS.md part 1). Before P12.5, `findByte`
is about 1.4% of `one_literal`. Reprofile after P12.6 on a rare hit, a complete miss,
a dense hit and a no-prefilter control. Identify the actual primitive and callers,
including generated or inlined symbols. Use absolute time, throughput and measured
end-to-end opportunity. If `memmem` is hot, include a long needle with repeated
near misses as well as the short needles from the benchmark.

- If a primitive warrants work, measure a pure Lean change first. For `memmem`, use
  the portable Two-Way and short-haystack Rabin-Karp choices in `memchr-2.8.3` and
  benchmark finder setup separately from repeated searches with the same needle.
  Add C only for a primitive whose measured residual cost qualifies under the
  FFI policy. Keep its Lean logical body in `Leangrep/Memchr.lean` and preserve
  its absolute offsets, clamped bounds and empty-needle contract. Update the
  lakefile, CLAUDE.md and D-030's scope if adding `c/leangrep_memchr.c`.
- Done when: the profile and timings justify skipping the work, or the chosen
  change improves the workload that attributed time to it. For a Two-Way port,
  run the five reference tests and compare against the naive search. For each C
  primitive, compare its native entry point against an independently callable
  pure Lean body. Use at least 10,000 fixed-seed cases per changed primitive with
  explicit periodic inputs, boundary positions, empty or overlong needles where
  applicable, and out-of-range bounds. Run the `memchr` suite and difftests.

- **Done in session 127** (2026-11-22; PROGRESS.md has the numbers). The naive memmem
  was 73% of a miss, through a closure call per byte. `Memchr.lean`: first-order `USize` byte
  loops; memmem's portable path (`Finder`/`FinderRev`, Two-Way forward and reverse, the scalar
  packed-pair prefilter and `PrefilterState`; no Rabin-Karp, same answers); the naive search
  kept as `findNaive`/`rfindNaive`. `Choice.memmem` and `ByteSlice.findIter` build the finder
  once; `replaceBytes` goes through `memchr` as Rust's does. Suite `memchr`: twoway.rs's five
  tests and 10,000 fixed-seed cases per primitive; `searcher-linebuffer`: 10,000 for
  `replaceBytes`. `one_literal` 0.114 s to 0.023 s, `one_dense` 0.141 s to 0.052 s, a 16 MiB
  near-miss count 982 ms to 24 ms. No C: at most 10 ms of search remains on a 15.6 MB miss
  (Performance note "Byte-at-a-time memchr"). Finder setup (about 200 ns) measured separately;
  no caller in the binary builds one per search, so Rabin-Karp stays skipped.

### P12.8 Measure again; plan what is left: split into P12.8a and P12.8b (session 128)

The text below is the task as written in session 119; P12.8a did the measuring and planning,
P12.8b takes the bounded view ("prototype the approved PR-8 bounded view"), and P12.9 to
P12.13 are the next tasks P12.8a wrote.


Rerun and profile the P12.1 matrix. Compare each case to the preceding revision and
to P12.1. Extend the matrix with the following controls before using it to rank work.

- **Dense multiline count.** Use `-U -c 'x\n'` on files of 1 and 4 MiB made from
  repeated 16-byte lines (`aaaaaaaaaaaaaax` followed by LF). Keep `one_every_line`
  for the line path. The original `one_multiline` finds no match on this corpus.
  Session 119's dense count took 1.79 s and 14.54 s. At 4 MiB, 9,845 of 14,526
  samples were under the copy in `MultiLine.find`. Retest scaling and prototype
  the approved PR-8 bounded view if repeated copying remains a major cost.
  Compare the bounded view and copying path on output,
  look-around and offsets before extending it to reader or sink buffers.
- **Misses and output.** A case-sensitive miss with no output isolates skipping.
  Keep the two-size Standard and JSON output tests, record peak RSS, and normalize
  JSON durations as in the difftests. If buffering per file remains limiting,
  measure D-005's IO sink wrapper on a long stream and check partial writes, closed
  pipes and stats before deciding whether to add it.
- **Capture and fallback costs.** Pair `one_only_matching` with a count-only run
  of the same pattern. Its original profile is about 98% under the candidate-line
  `searchHalf` call chain, so it gives little evidence for a capture backtracker.
  If candidate-line searches still dominate with many capture groups, test keeping
  only implicit slots for `Core.search`/`searchHalf`, using `Captures.matches`.
  Measure explicit capture searches separately before planning a bounded backtracker.
  Evaluate cache reuse separately from buffer windows using `one_every_line` and
  dense captures. The cache boundary change needs a proposal.
- **Alternations and case-insensitive literals.** Check `one_alternate`,
  `tree_alternates_casei` and the case-insensitive literal case after P12.5. Compare
  a scalar set of more selective candidate starts derived from mandatory prefixes
  with the plain PikeVM before proposing a multi-literal engine. Such a filter can
  nominate starts for verification, including in overlapping and prefix-sharing
  cases. Measure false-candidate density on common prefixes too. Porting
  Aho-Corasick requires a proposal under D-013.
- **Unicode assertions.** `isWordStartHalfUnicode` takes an inclusive 18% of
  `tree_word` at P12.1. Profile a Unicode boundary pattern with no selective
  literal as well. `Unicode.isWordCharacter` currently searches the Unicode table
  for non-word ASCII. Compare an ASCII return path and, if UTF-8 decoding remains
  hot, an ASCII-side check in `Util/Look.lean`. Preserve malformed UTF-8 behavior.
- **No selective literal.** Rank `tree_no_literal` and `tree_unicode_greek` for a
  lazy DFA or a bounded dense DFA experiment with the existing Phase 16 code.
  Include build time and memory, cache churn, engine fallback and Unicode-word
  assertions. The determinizer's allocation note matters for a runtime dense
  builder. Treat D-022 `ReverseSuffix` match bounds as a separate correctness task.
- **Walk and compile.** Repeat short process workloads before attributing their
  time. A many-root walk can measure the parent matcher cache, and an ignore-heavy
  tree can measure globset's literal, extension, prefix and suffix strategies.
  Add a large `-F -f` word list on an empty file to test compile scaling separately
  from the single-pattern `start_*` cases. Retain P14.2's reverse NFA limit behavior.

Before relying on the matrix for acceptance, make `bench.sh` distinguish timeout
and profiler failure from a complete run. It currently returns success after a
timeout and can read a stale profile. Handle oracle timeouts too. Record raw
repeat timings and binary/corpus identity, and keep timing and output verification
paired with the same run or check outputs on every repetition. Validate any new
case against rg, using the existing timed-output normalization for JSON.

- Done when: the expanded matrix has matching outputs and statuses and valid profiles,
  with the before/after timings and remaining hot paths recorded in PROGRESS.md.
  Write the next tasks with their specific workload and expected measurable gain.

### P12.8a `[x]` Measure the expanded matrix; write the next tasks

- Done when: the expanded matrix has matching outputs and statuses and valid profiles,
  with the before/after timings and remaining hot paths recorded in PROGRESS.md.
  Write the next tasks with their specific workload and expected measurable gain.
- **Done in session 128** (2026-11-22; PROGRESS.md has the tables). `scripts/bench.sh`: both
  binaries under the timeout, every run (profiled ones too) checked against rg's first run,
  incomplete runs make it exit 1, raw times, peak RSS, binary and corpus hashes, `-P N`
  summed profiles with ASLR off, `json_*` cases normalised, 16 control cases on fixtures in
  `.lake/bench/gen/`. All 43 cases `ok` for this binary and for `2d5fb07`'s. Hot paths, by
  case: the multiline copy (95.4% of `ml_dense_4m`, 9.43 s, 14.2 times `ml_dense_1m` for 4
  times the input); globs matched one PikeVM at a time (97.8% of `walk_ignore_rules`, 5.26 s;
  45% of `tree_files`); several needles with no prefilter (`tree_alternates` 1.44 s,
  `one_alternate_casei` 3.57 s; PikeVM 95 to 99%); Unicode tables in `isAlphanumeric` at
  startup (78% of `start_literal`'s CPU) and in word boundaries (32% of
  `one_unicode_boundary`, 4.28 s); no selective literal (`tree_no_literal` 2.86 s, PikeVM 97%);
  parents' ignore files re-read per root (53% of `walk_many_roots`).

### P12.8b `[x]` Searcher haystack windows (PR-8's bounded view)

The approved PR-8 (A-19). `MultiLine.find` (`Searcher/Glue.lean`) copies the rest of the
buffer for every match, and `findByLineFast` (`Searcher/Core.lean`) the rest of the buffer for
every candidate line. Session 128: `ml_dense_4m` (`-U -c 'x\n'`, 4 MiB of 16-byte lines) 9.43 s
with 95.4% of 9,451 samples in `lean_byte_array_copy_slice` under `MultiLine.find`, and 14.2
times `ml_dense_1m`'s 0.666 s; `one_every_line` 1.382 s with 27.3% of 1,398 samples in the same
copy under `findByLineFast`; `one_dense_captures` 17.7%.

- Read PR-8 first. A view is a backing array plus the logical haystack's bounds and a search
  span; the whole-array entry points stay, and a generic matcher keeps the copying fallback.
  The `Matcher` change is the "Sub-slice copies" note's upgrade path: say in the module
  headers what changed and why; a change to an `Api.lean` needs its own proposal first.
- Tests: offsets at the matcher boundary equal those from a materialised slice; anchors and
  word boundaries at a fresh haystack after a previous match (D-025); invalid UTF-8 at view
  edges; CRLF; binary detection; offset translation through the sink. A fixed-seed comparison
  of the view and the copying path (at least 2,000 cases over the searcher configurations of
  P12.6's `inner ...` checks), and the difftests.
- Done when: those tests pass; `ml_dense_4m` takes at most 1.0 s and at most 5 times
  `ml_dense_1m` (`scripts/bench.sh -n 3 ml_dense`, both `ok`); `one_every_line` at most
  1.10 s; every bench case `ok`. Cache reuse is not part of it (4.1% of `one_every_line` is
  `createCache`; not planned).
- **Done in session 129** (2026-11-22). `Input.haystackStart` and the look assertions' `start`;
  `Matcher.findWindow` and `findCandidateLineWindow` with copying defaults, overridden by
  `RegexMatcher`; the searcher's two per-match copies replaced. Only the start is windowed
  (both callers search to the buffer's end). `ml_dense_1m` 0.086 s, `ml_dense_4m` 0.301 s,
  `one_every_line` 0.998 s, all 44 cases `ok`; 20,548 new checks in `grep-regex`. PikeVM-bound
  cases became 1 to 12% slower, code placement by `perf stat` (PROGRESS.md Performance notes).
  The printer's per-match copy (`findIterAtInContext`, a window with an end) is left: 13.5% of
  `one_dense_captures`, a candidate task in the "Sub-slice copies" note.

### P12.9 `[x]` ASCII paths for Unicode predicates: startup and word boundaries

Session 128: `start_literal` (a literal on an empty file) 13 ms against rg's 4 ms; 30 summed
runs, 224 samples, 174 (77.7%) under `RegexSyntax.Ast.Parse.isAlphanumeric`, called by
`Ignore.TypesBuilder.add` on every default type name: its first call decodes the alphabetic
and numeric tables (`UnicodeTables.sections`, `splitOnAux`), about 5.8 ms per run. Every
invocation pays it. `one_unicode_boundary` (`-c '\b\w{12}\b'`, no selective literal) 4.28 s:
`LookMatcher.matches` 51.5% and `UnicodeTables.contains` 32.2% of 4,289 samples
(`Utf8.decodeLast` 8.3%).

- `isAlphanumeric` and `Unicode.isWordCharacter` answer ASCII from a byte test and reach the
  tables only above 0x7F; then, if decoding is still hot, an ASCII check on the byte before
  decoding in `Util/Look.lean`'s word-boundary looks. Malformed UTF-8 keeps its answer.
- Tests: the ASCII path against the tables for all 128 ASCII scalars, both predicates; the
  look-around answers at every position of fixed-seed byte strings (ASCII, multi-byte,
  malformed) against the old code (at least 10,000 positions); the difftests.
- Done when: `start_literal` at most 0.009 s and `one_unicode_boundary` at most 3.4 s
  (`bench.sh -n 3`, `ok`), and the tests pass.
- **Done in session 130** (2026-11-22). `isAlphabetic`, `isAlphanumeric` (the standard
  library's own ASCII path) and `isWordCharacter` answer ASCII without a table;
  `Util/Look.lean`'s `IsWordChar.after`/`before` test an ASCII byte next to the position
  without decoding and serve all six Unicode word assertions. `start_literal` 0.012 to
  0.007 s, `one_unicode_boundary` 4.282 to 2.342 s (back to back, both `ok`); `asciiPaths` in
  `syntax-unicode` and `asciiByteChecks` in `automata-look` (10,000+ positions against the
  decoding code).

### P12.10a `[x]` globset's match strategies

Split in session 129 (A-20): P12.10a is the task as written in session 128, P12.10b (after
P12.11) moves the prefix and suffix strategies onto P12.11's packed Rabin-Karp.

D-013 candidate 4. `GlobSet` (`Leangrep/Globset.lean`, marker "one regex per glob") runs one
`meta` regex per glob for every path. Session 128: `walk_ignore_rules` (`--files` with 1,000
rules in an `--ignore-file`, `.lake/bench/gen/ignore.txt`: 200 each of a name, `*.x`, `x*`,
`*x` and `**/x/*.[ch]`) 5.26 s against rg's 0.025 s, 97.8% of 5,345 samples under
`GlobSet.matchesCandidate`; `tree_files` 0.048 s against 0.009 s, 45.1% of 859 samples there
(`tree_word` 26.0%, `tree_type` 29.4%, 20 runs each). Gitignore globs have
`literal_separator`, under which glob.rs's `prefix()` and `suffix()` return `None` for a
`*` that is not a recursive `**`: so of the five shapes only the names (basename literals)
and the extensions leave the regex set. Each shape alone (200 rules, one run): names 0.894 s,
extensions 1.518 s, `x*` 0.890 s, `*x` 1.467 s, `**/x/*.[ch]` 0.881 s (rg 10 to 13 ms each).
`walk_ignore_strategies` (the 400 names and extensions, `gen/ignore_strategies.txt`) 2.303 s,
rg 0.010 s.

- Port `GlobSetBuilder::build`'s split (lib.rs): `LiteralStrategy`, `BasenameLiteralStrategy`,
  `ExtensionStrategy`, `PrefixStrategy`, `SuffixStrategy`, `RequiredExtensionStrategy`,
  `RegexSetStrategy`, with `Glob`'s `literal`, `basename_literal`, `ext`, `required_ext`,
  `prefix`, `suffix` (glob.rs). `Std.HashMap` stands in for Rust's maps. Rust's prefix and
  suffix strategies use Aho-Corasick, which D-013 skips: loop over the prefixes and suffixes
  (a `ponytail:` marker naming P12.10b).
  `RegexSetStrategy` is one multi-pattern regex with `which_overlapping_matches`; the port's
  PikeVM has no overlapping search, so port `which_overlapping_imp` (pikevm.rs) or keep one
  regex per remaining glob with a marker, and say which.
- Tests: globset's own strategy tests in lib.rs and glob.rs under their names; every strategy
  against the one-regex-per-glob path on fixed-seed globs and paths (at least 10,000 pairs,
  `matches`, `matchesInto` order, gitignore's last-match rule); the difftests.
- Done when: `walk_ignore_strategies` at most 0.1 s, and `walk_ignore_rules` at most 3.5 s
  with one regex per remaining glob (the three regex shapes alone took 3.24 s) or at most
  1.0 s with a multi-pattern set (`bench.sh -n 3`, `ok`); `tree_files` recorded; the tests
  pass; D-013 amended; the `ponytail:` marker gone or narrowed.
- **Done in session 144** (2026-11-22). `Strategy` in `Globset.lean`; `MatchStrategy` and the
  extraction methods in `Glob.lean`; one regex per remaining glob (no overlapping PikeVM search),
  prefix and suffix as loops (P12.10b). `walk_ignore_strategies` 2.303 to 0.021 s,
  `walk_ignore_rules` 5.26 to 2.943 s, `tree_files` 0.048 to 0.018 s (all `ok`, `-n 3`).
  Tests in `glob`: the 46 `extract_*` cases and 10,000+ fixed-seed (set, path) pairs.

### P12.11 `[x]` A prefilter for several needles (PR-9 option A, accepted as A-20)

Session 128: shapes whose prefix literals are several needles, one longer than a byte, get no
prefilter (Performance note "No prefilter for several longer needles"), and the PikeVM is 95
to 99% of their samples: `tree_alternates` 1.443 s (rg 0.015), `one_alternate` 1.381,
`one_literal_casei` 1.345 (26,550 samples over 20 runs), `tree_literal_casei` 1.431,
`tree_alternates_casei` 3.676, `one_alternate_casei` 3.571. One needle (`one_literal`) takes
0.024 s.

- PR-9 option A: aho-corasick 1.1.4's `packed/rabinkarp.rs` and the `Patterns` it reads, as
  a new `Choice` in `Util/Prefilter.lean`. Keep its buckets and verification reachable on
  their own: P12.10b uses them for globset. What the extractor gives (session 128, `Prefilter.prefixes`,
  leftmost-first): the alternation 4 exact needles of 9 to 13 bytes; `-i Utf8Sequences` 8
  inexact needles of 4 bytes (2,188 occurrences of `(?i)utf8` in `one.txt`'s 15.6 MB);
  `-i` alternation 34 inexact needles of 3 bytes (25,681 occurrences). First measure the
  false-candidate density of the chosen scan on these six cases and on a prefix-sharing set,
  and compare with the plain PikeVM.
- Tests: the prefilter against a naive multi-needle search (at least 10,000 fixed-seed cases,
  overlapping and prefix-sharing needles, out-of-range spans); `automata-prefilter`'s
  comparisons extended to the new `Choice`; the difftests.
- Done when (provisional: set from the one-needle cases before the density is measured; a
  session that measures otherwise records why and proposes the number): `one_alternate` and
  `one_literal_casei` at most 0.3 s, `tree_alternates_casei` at most 0.8 s (`bench.sh -n 3`,
  `ok`); the tests pass; D-013 amended.
- **Done in session 145** (2026-11-22). `Leangrep/AhoCorasick/Packed/RabinKarp.lean` and
  `Choice.rabinKarp` (after the byte set). Candidates are exact needle occurrences (a hash hit
  is verified), so the false-candidate density is the needles' own: 2,188 and 25,681 in
  `one.txt` for the two inexact cases (session 128); the PikeVM confirms each. `bench.sh -n 3`,
  all `ok`: `one_alternate` 1.381 to 0.098 s, `one_literal_casei` 1.345 to 0.099,
  `tree_alternates` 1.443 to 0.127, `tree_literal_casei` 1.431 to 0.130, `tree_alternates_casei`
  3.676 to 0.184, `one_alternate_casei` 3.571 to 0.156 (targets 0.3, 0.3, 0.8). Tests: 12,000
  fixed-seed cases against a naive search in `automata-prefilter`.

### P12.10b `[x]` globset's prefix and suffix strategies on the packed Rabin-Karp (A-20)

Depends on: P12.10a, P12.11. A-20 asked for this part of P12.10 once PR-9 was accepted.
Rust's `PrefixStrategy` and `SuffixStrategy` (`globset/src/lib.rs`) run an Aho-Corasick
automaton with `find_overlapping_iter` over `path_prefix(longest)` (`path_suffix`) and keep
the matches that start at 0 (end at the path's end); `matches_into` sorts and deduplicates at
the end (`GlobSet::matches_candidate_into`), so only the set of patterns counts. P12.11's
module is leftmost-first and not overlapping, so its search loop does not fit; its buckets
and verification do.

- Prefixes: bucket each prefix by the hash of its first `minLen` bytes (the shortest prefix's
  length), look up the path's first `minLen` bytes, verify each candidate as a prefix.
  Suffixes: the same on the last `minLen` bytes. Paths shorter than `minLen` match nothing.
  Every pattern that starts at 0 (ends at the end) is found, which is what the overlapping
  iteration gives Rust. P12.10a's loop stays as the test oracle; its `ponytail:` marker goes.
- Workload: first find which globs reach these strategies in rg's use (gitignore globs have
  `literal_separator`, under which `prefix()`/`suffix()` give `None` for a plain `*`: check
  `-g` overrides, `--type-add` and `--iglob` in `ignore/src/overrides.rs` and `types.rs`), and
  add a bench case of 400 of them to `.lake/bench/gen/`.
- Tests: both strategies against P12.10a's loop on at least 10,000 fixed-seed glob sets and
  paths (shared prefixes, a prefix equal to the path, paths shorter than every prefix,
  `is_match`, `matches_all`, `matches_into`); globset's own tests; the difftests.
- Done when: the tests pass; the new bench case is `ok` and no slower than P12.10a's loop
  (`bench.sh -n 3`, the numbers recorded, the target set from them as in P12.11); D-013
  amended.
- **Done in session 146** (2026-11-22). `RabinKarp.newSuffix`, `prefixIds`, `suffixIds`
  (`RabinKarp.lean`); `Strategy.prefix`/`suffix` hold the literals and the table. Workload: under
  `literal_separator` (gitignore, `-g`, type globs) prefix is unreachable (`a/**` becomes
  `a/**/*`), suffix is `**/a/b`; new bench case `walk_ignore_suffix` (400 `**/w/x`, `**/w/y/z`
  rules, `.lake/bench/gen/ignore_suffix.txt`): 0.058 s with P12.10a's loop, 0.020 s now (rg
  0.009), `ok`. Tests: `prefixSuffixTests` in `glob` (12,000 (set, path) pairs against one
  regex per glob; 600+ prefix and suffix globs; a mutation of the suffix window is caught) and
  7 difftest cases (`core-walk.sh`). The loop is not kept as an oracle: the regex path is a
  stronger one.

### P12.12 `[x]` No selective literal: measure a DFA before choosing one

Session 128: `tree_no_literal` 2.864 s (rg 0.043), `one_no_literal` 2.713 (rg 0.034),
`tree_unicode_greek` 1.365 (rg 0.036); `PikeVM.searchImp` 94.7 to 97% of each (2,958, 2,733,
1,361 samples), the epsilon closure about 60%. rg runs these on its lazy DFA.

- An experiment, not a strategy: build the forward dense DFA (Phase 16) of each pattern with
  rg's limits (`crates/regex/src/config.rs`: `dfa_size_limit` 1 MiB, `dfa_state_limit` 1,000
  NFA states) and record build time, memory, state count, whether it gives up, and the search
  time of a forward half search over `one.txt` against the PikeVM's. Unicode word boundaries
  make Rust's DFAs quit on non-ASCII; record how often that happens on the corpus. Read
  `meta/wrappers.rs`, `strategy.rs` and `stopat.rs` for what a `Core` with a DFA needs, and
  `hybrid/` for the lazy DFA's size.
- Done when: the measurements are in PROGRESS.md and a proposal (dense DFA in `meta`, or a
  lazy DFA port; D-006, D-024) is in DECISIONS.md part 3 with the expected gain from them.
- **Done in session 147** (2026-11-22). The experiment is `tools/dfaprobe/DfaProbe.lean` (lake
  target `dfa_probe`, not a default target). Results in PROGRESS.md and DECISIONS.md PR-11
  (status: proposed): under rg's limits no dense DFA exists for the no-literal shapes (7,945 and
  660 NFA states exceed the 256 KiB forward limit); unlimited, the five-word DFA is 15,897
  states and a scan visits 77; DFA search 3 to 6 times faster than the PikeVM. Recommendation:
  port the lazy DFA (`hybrid/`) in two stages. No task is written until the user answers PR-11
  (the tasks would be P12.14a forward, P12.14b reverse).
- **Session 149:** the user accepted (A-21). The tasks are Phase 17, P17.1 to P17.5 with
  P17.6a and P17.6b (PR-12, A-22), cut by what can be tested and not into a forward and a
  reverse half (D-031).

### P12.13 `[x]` The parent-matcher cache (PR-10, accepted as A-20)

Session 128: `walk_many_roots` (`--files` with the 42 directories two levels under the tree as
roots) 0.080 s against rg's 0.009 s; `Ignore.addParents` 52.8% of 1,481 samples (20 runs),
`GlobSet.new` 41.6% (each root rebuilds its parents' gitignores). Performance note
"Parent-matcher cache".

- PR-10: keep dir.rs's map of compiled parent matchers in the walk; `DirApi.addParents`
  (`Leangrep/Ignore/Api.lean`) takes the map and returns it (the accepted `Api.lean` change).
- Done when: `walk_many_roots` at most 0.045 s (`bench.sh -n 3`, `ok`); a test that two roots
  under one parent read its ignore files once and match as before; the difftests.


## Phase 17: the lazy DFA (`hybrid/`)

Planned in session 149 from the user's request (DECISIONS.md A-21: PR-11 option A). D-031
records what was read and measured. Rust paths are under `regex-automata-0.4.15/src/` unless
they name another crate; new Lean modules go under `Leangrep/RegexAutomata/Hybrid/`.

How the reference works, which the tasks follow:

- A lazy DFA is the determinizer of Phase 15 run at search time. `hybrid::dfa::DFA`
  (`hybrid/dfa.rs:118`) is immutable: its configuration, the NFA, the byte classes, the
  `StartByteMap`, the quit set and the cache capacity. Everything a search builds lives in a
  `Cache` (`:1777`): the transition table `trans` (one row of `1 << stride2` IDs per state),
  the start table `starts`, the states (`Vec<State>`, the byte form of P15.7), a map from
  state to ID, and the determinizer's scratch space (`sparses`, `stack`, one state builder).
- A `LazyStateID` (`hybrid/id.rs:169`) is the state's offset in `trans` (index times stride),
  with five tag bits on top: unknown, dead, quit, start, match. A search follows `trans`
  while the ID is untagged; a tagged ID sends it to the slow path. A transition never taken
  holds the unknown ID. `next_state` (`:1215`) then calls `cache_next_state` (`:2119`):
  `determinize::next` on the state's bytes, look the new state up in the map, add it if it
  is new (`add_state`, `:2285`), write the transition.
- Three sentinel states are always present, in this order: unknown (offset 0), dead (one
  stride), quit (two strides) (`init_cache`, `:2517`). All three are `State::dead()`, and the
  map holds only the dead one, so a state with no NFA states gets the dead ID.
- A start state is built on first use, one per `Start` configuration and anchored mode
  (`start_state`, `:1554`; `cache_start_group`, `:2174`; `cache_start_one`, `:2211`), and is
  tagged as a start state only under `specialize_start_states`.
- When the next state does not fit in `cache_capacity` (`state_fits_in_cache`, `:2772`), or
  the ID space is used up, the cache is cleared (`try_clear_cache`, `:2360`; `clear_cache`,
  `:2457`): all tables emptied, the sentinels added again, and the state the search stands
  in added back under a new ID (`StateSaver`, `:2819`). With `minimum_cache_clear_count`
  set and the count already reached, a clear fails if no efficiency threshold is configured
  or if bytes searched since the last clear are below the configured threshold times the
  current state count; the search
  then returns `MatchError::gave_up`. The bytes searched come from `search_start`,
  `search_update` and `search_finish` (`:1954-1990`), which the search loop calls.
- The search (`hybrid/search.rs`) is the dense DFA's (P15.4) with a cache: `find_fwd` and
  `find_rev` with `init_*` and `eoi_*`. Matches are delayed by one byte, as there. It has the
  prefilter branches the dense port left out, and they are ported here (D-031).
- `hybrid::regex::Regex` (`hybrid/regex.rs:82`) is two lazy DFAs: forward, and a reverse one
  built from the reverse NFA with `MatchKind::All`, no prefilter, start states not
  specialised (`:788-805`). `try_search` (`:442`) finds the end forward, then the start with
  an anchored reverse search of `input.start()..end`.
- `meta`'s `Core` holds one such regex (`meta/wrappers.rs:509-750`). A search tries it first;
  on a quit or a give-up it runs the engine that cannot fail (`meta/strategy.rs:706-861`).

What is not ported, with the reason in D-031: the overlapping searches
(`try_search_overlapping_fwd`/`_rev`, `try_which_overlapping_matches`, `OverlappingState`,
`find_overlapping_*`: as for the PikeVM and the dense DFA); `meta`'s dense-DFA wrapper
(`wrappers::DFA`), `ReverseHybrid`, `meta/stopat.rs` and `meta/limited.rs` (only the three
reverse strategies call the last three, D-006); the `nfa_shrink` suite test
(`range_trie.rs`, D-024); `quit_panics`.

Order (session 149, continued; the user accepted PR-12 option A, DECISIONS.md A-22): P17.1
to P17.4, P17.6a, P17.6b, P17.5, which is the file order. P17.6 stands before P17.5 because
a lazy DFA on a cache made anew by every call would slow the cases that make one short call
per line (D-031's table: `one_every_line`, 797,435 calls on `Core`; `one_surrounding_words`,
3,853 candidate lines), and P17.5 may not slow a case.

### P17.1 `[x]` Lazy DFA: state IDs, errors, configuration, the builder
- Depends on: P15.8 (and with it P15.1 and P15.2: byte classes, `StartByteMap`), P14.1
- Rust: `hybrid/id.rs` (all, 111 code lines); `hybrid/error.rs` (all, 159);
  `hybrid/dfa.rs`: `MIN_STATES`, `SENTINEL_STATES` (`:42-50`), `DFA` (`:118`) with
  `pattern_len`, `byte_classes`, `get_config`, `get_nfa`, `stride2`, `stride`,
  `memory_usage` (`:385-455`), `Config` (`:2880`, its setters, the getters `:3732-3800`,
  `get_minimum_cache_capacity` `:3818`, `byte_classes_from_nfa` `:3832`, `quit_set_from_nfa`
  `:3866`, `overwrite` `:3896`), `Builder` (`:3991`, `build_from_nfa` `:4072`),
  `minimum_lazy_state_id` (`:4301`), `minimum_cache_capacity` (`:4335`)
- Lean: `Hybrid/Id.lean`, `Hybrid/Error.lean`, `Hybrid/Dfa.lean` (namespace
  `Leangrep.RegexAutomata.Hybrid`; the DFA is `Hybrid.DFA`, D-021).
  - `LazyStateID` wraps a `UInt32` with Rust's bits: `MAX_BIT` 31, the masks unknown, dead,
    quit, start, match from bit 31 down, `MAX = MASK_MATCH - 1` (2^27 - 1). `new` fails above
    `MAX` with `LazyStateIDError`, whose text is Rust's.
  - `BuildError` (four kinds), `StartError` (three) and `CacheError` with Rust's `Display`
    texts. `StartError` is the lazy DFA's own type: its `Cache` kind is not in
    `Dfa/Automaton.lean`'s `StartError`.
  - `Config` fields are `Option`s with Rust's defaults, as `Dense.Config` (P16.1):
    `match_kind` leftmost-first, `pre` none, `starts_for_each_pattern` false, `byte_classes`
    true, `unicode_word_boundary` false, no quit bytes, `specialize_start_states` false
    (the `prefilter` setter turns it on when it was unset and a prefilter is given, `:3091`),
    `cache_capacity` 2 MiB, `skip_cache_capacity_check` false, `minimum_cache_clear_count`
    and `minimum_bytes_per_state` none. `pre` holds a `Util.Prefilter` (P12.5).
  - `build_from_nfa` in Rust's order: the quit set (every byte from 0x80 when the NFA has a
    Unicode word boundary and the heuristic is on; an error when it is off and the set does
    not cover them), the byte classes with the quit set added (`ByteClassSet.addSet`), the
    minimum cache capacity against the configured one (an error, or the minimum under
    `skip_cache_capacity_check`), `minimum_lazy_state_id`, `stride2`, the `StartByteMap`.
  - `minimum_cache_capacity` is Rust's sum exactly. Its sizes are constants of the 64-bit
    reference build, named in the module: a `LazyStateID` and an NFA `StateID` are 4 bytes,
    a `State` (`Arc<[u8]>`) is 16.
  - `Builder.build` and `build_many` compile with captures off (`:4021-4035`), through
    `syntax` and `thompson` as `Dense.Builder` has them.
- Oracle: feature `hybrid` for regex-automata in `tools/oracle/Cargo.toml` (it adds no crate:
  the feature is `alloc` and `nfa-thompson`), and a subcommand `hybrid`. A corpus line has
  options and tab-separated patterns, as `dfa-corpus.txt`: `all`, `each`, `noclasses`, `uwb`,
  `specialize`, `reverse`, `quit=<byte>`, `lineterm=<byte>`, `utf8=false`, `cap=<n>`,
  `skipcheck`. Accept repeated quit bytes and the inclusive hex range `quit=0x80..0xFF`.
  Generate records through the public API in the read-only reference, using the same NFA
  for the minimum-capacity query and the build. Record one of three outcomes:

  | Outcome | Golden fields |
  |---|---|
  | Build succeeds | Computed minimum, stride2, alphabet length, all 256 byte classes |
  | Build fails after the minimum is available | Computed minimum and build error text |
  | Quit-set configuration prevents computing the minimum | Minimum-query error and build error text |

  Check that quit bytes are separated from ordinary bytes. Adjacent quit bytes can share a
  class. Use `scripts/hybrid-corpus.txt` and `testdata/golden/hybrid.jsonl`.
- Done when: `lake test -- automata-hybrid` (new suite, `Tests/AutomataHybrid.lean`) passes
  with 0 failed and
  - at least 60 corpus lines agree with their records in every field, among them: an empty
    pattern list; one, three and 100 patterns with and without `each`; `noclasses`; `reverse`;
    `\b` with `uwb` and with `quit` on every byte from 0x80; a large Unicode class; at least
    4 lines whose build fails with the capacity error (its text carries both numbers) and 2
    with the Unicode word boundary error; `cap=0 skipcheck`. For one fixed NFA, run at its
    computed minimum and one byte below, each with and without `skipcheck`. Only the
    below-minimum build with checking enabled fails;
  - `LazyStateID`: each tag set and read back, `new` at `MAX` and `MAX + 1`, and the error
    text; `unicode_word_implicitly_works`'s configuration builds.

### P17.2 `[x]` Lazy DFA: the cache, start states, transitions, clearing
- Depends on: P17.1, P15.8
- Rust: `hybrid/dfa.rs`: `next_state` (`:1215`), `next_state_untagged` (`:1343`),
  `next_eoi_state` (`:1506`), `start_state` (`:1554`), `start_state_forward` (`:1593`),
  `start_state_reverse` (`:1630`), `match_len` (`:1716`), `match_pattern` (`:1741`), `Cache`
  (`:1777`, `new` `:1875`, `reset` `:1940`, `search_start`/`_update`/`_finish` `:1954-1990`,
  `search_total_len`, `clear_count`, `memory_usage` `:2021`), `SearchProgress` (`:2048`),
  `Lazy` (`:2081-2675`, every method), `LazyRef` (`:2677-2816`), `StateSaver` (`:2819`),
  `DFA::create_cache` and `reset_cache` (`:298`, `:346`)
- Lean: the rest of `Hybrid/Dfa.lean`.
  - `Cache` is a structure; what Rust does through `&mut Cache` runs in `StateM Cache`, as
    the PikeVM's cache does. `Lazy` and `LazyRef` are not types: their methods are functions
    of the DFA in that monad (`LazyRef`'s are pure functions of the DFA and the cache).
  - Use `ExceptT Error (StateM Cache)` for fallible operations through P17.4. Running one
    returns `(Except Error Result, Cache)`. Carry that cache through success, quit and
    give-up, including a failed attempt to insert a transition. The next call observes the
    states and search progress produced before the error.
  - In `cache_next_state` save the source if insertion might clear for space or ID exhaustion.
    Look up the destination before clearing. After insertion recover the saved source ID
    before writing the transition. A clear may reassign its old offset to a different state.
  - `trans` and `starts` are arrays of `LazyStateID`; `states` an array of `State`;
    `states_to_id` a `Std.HashMap State LazyStateID` (only looked up, never iterated, as in
    `Dfa/Determinize.lean`). The scratch builder is not kept: `Util/Determinize.lean`'s
    `next` takes a fresh `StateBuilderEmpty` (its `ponytail:` note stands).
  - The order of everything that numbers states is Rust's: the three sentinels, then states
    in the order searches reach them; an ID is `trans.size` when its state is added; the
    quit transitions are written when a state is added (`:2313-2318`), not for a sentinel.
  - `start_state` checks the look-behind byte against the quit set before anything else
    (`:1564-1566`). The start configuration comes from `Util/Start.lean`'s
    `fromInputForward`/`fromInputReverse`, which already honour `Input.haystackStart`
    (P12.8b, P12R.3).
  - `memory_usage` is Rust's sum with the sizes of P17.1. One term is approximate (D-031):
    Rust adds `stack.capacity()` times 4, the port's stack is empty between calls and added
    0 (`ponytail:`; P17.3b models it). The scratch builder's term is 0 in Rust too whenever the sum is
    compared with the capacity, because the builder is taken out of the cache first
    (`get_state_builder`, `:2655`). So the port's cache may clear a few states later than
    Rust's at the same capacity. Later clear points can change IDs and give-up offsets.
  - `try_clear_cache`'s decision (`:2360-2434`) and `clear_cache`'s bookkeeping
    (`clear_count`, `bytes_searched`, `progress.start`) are ported as written, the saved
    state included; the `trace!` lines are not.
- Oracle: `hybrid` gains `walk` records. A walk line adds a direction, an anchored mode
  (`no`, `yes`, a pattern index), a span and a haystack in hex to a P17.1 line. The record is
  the start state's ID and the ID after each byte of the span (`next_state`) and after the
  end of input (`next_eoi_state`), each as its derived `Debug` prints it (`LazyStateID(n)`,
  the raw value with its tags: the accessors are `pub(crate)`), then, for each match state on
  the way, `match_len` and its patterns; or the start error's text. A window has no Rust
  form: its record is the walk of the sliced haystack, and the port must give the same IDs
  on the window of the whole one. Each line starts
  on a new cache, so IDs depend only on the line; a line may chain a second haystack
  (`then=<hex>`) walked on the same cache, and `reset` between the two.
- Done (session 151). Where it differs from the text above: the walk records are their own golden
  file, `testdata/golden/hybrid-walk.jsonl`, from the oracle's `hybrid` subcommand fed by the
  generator `scripts/hybrid-walk-corpus.py` (`scripts/gen-golden.sh hybrid-walk`; TESTING.md
  section 3), not lines in `hybrid-corpus.txt`; a line that does not build is recorded as the
  build error. The record adds `mem0` (a new cache's `memory_usage`, which the port matches
  exactly) and each walk's `clears`.
- Done when: `lake test -- automata-hybrid` passes with 0 failed and
  - at least 150 walk records at the default capacity agree ID for ID: the patterns of
    P16.1's lines that the lazy DFA builds, forward and reverse; every `Start` configuration
    (the look-behind byte a word byte, `\n`, `\r`, a custom line terminator, none); `each`
    with an anchored pattern, and a pattern index out of range (the dead ID); `specialize`
    (start IDs tagged); `quit` (the quit ID on the byte, and the start error when the
    look-behind byte is a quit byte); a window (`Input.haystackStart` at the span's start:
    the start state is the one of an empty look-behind);
  - at least 20 walks at `cap=0 skipcheck` (the cache clears): at every position the port
    and the record agree on whether the state is a match, dead or quit state and on its
    patterns, and both cleared at least once (the IDs and the clear counts are not compared:
    D-031);
  - the doc examples of `next_state`, `next_eoi_state`, `match_len`/`match_pattern` and
    `specialize_start_states` (`:1186-1210`, `:1475-1501`, `:1662-1711`, `:3424-3461`) hold;
    at least 10 chained records agree ID for ID in both walks (the second walk reuses the
    first's states and transitions), and at least 4 with `reset` give the second walk the
    IDs of a new cache;
  - force a clear on an unknown edge, revisit the saved source via a fresh walk and take
    a different outgoing edge. Check its result against Rust. Exercise the companion case
    where the destination already exists under capacity pressure and the clear count stays
    fixed. Reset a populated cache onto a DFA with a different stride and pattern count.
    Compare its start states, transitions, matches and clear count with a fresh cache for it.

### P17.3 `[x]` Lazy DFA: the forward and reverse searches
- Depends on: P17.2, P12.5 (prefilters)
- Rust: `hybrid/search.rs`: `find_fwd` (`:13`), `find_fwd_imp` (`:50`), `find_rev` (`:296`),
  `find_rev_imp` (`:312`), `init_fwd`, `init_rev`, `eoi_fwd`, `eoi_rev` (`:667-763`),
  `prefilter_restart` (`:787`), `gave_up` (`:800`); `hybrid/dfa.rs`: `try_search_fwd`
  (`:589`), `try_search_rev` (`:790`); the test `heuristic_unicode_reverse` (`:4416`);
  `tests/hybrid/api.rs`
- Lean: `Hybrid/Search.lean` imports `Hybrid/Dfa.lean` and defines the search loops and
  both `try_search_*` wrappers in the DFA namespace. The wrappers call
  `Util/Empty.lean`'s `skipSplitsFwd`/`Rev`. Higher layers import the search module.
  - One transition per iteration in place of Rust's loop unrolled four times, as
    `Dfa/Search.lean` (P15.4): the states visited and the result are the same. The search
    progress is not: Rust calls `search_update` only before a `next_state` that leaves the
    unrolled loop (the tagged branch and the unknown branch), so the port calls it exactly
    there (before each call of `next_state`, never in the step that only reads the table),
    and `search_start` and `search_finish` where Rust does. `try_clear_cache` reads these
    numbers.
  - The step that only reads `trans` does not write the cache: read the table from the
    cache's value and enter `StateM` for `next_state` alone, so that a search over known
    transitions allocates nothing.
  - The prefilter branches are ported (`:72-84`, `:233-262`): the prefilter runs once before
    the loop and again each time the search is in a start state (IDs tagged as start states
    only under `specialize_start_states`), with `prefilter_restart` when the NFA has
    look-around in its prefix (`look_set_prefix_any`). On the initial hit recompute that
    context-dependent start even if the candidate starts at the current byte. Inside the
    loop, jump and recompute only when the candidate advances, so a self-loop makes progress.
    An anchored search has no prefilter.
  - `eoi_rev` and the reverse start honour `Input.haystackStart` as `Dfa/Search.lean` does
    since P12R.3: the end of input is the window's start, and the quit offsets are positions
    in the backing array.
  - Errors: a `CacheError` from `next_state` becomes `MatchError.gaveUp` at the current
    position; a quit state becomes `MatchError.quit` with the byte and its offset.
- Done (session 152). Where it differs from the text above: the tests are their own suite,
  `automata-hybrid-search` (`Tests/AutomataHybridSearch.lean`), which `lake test -- automata-hybrid`
  runs with `automata-hybrid` (a name that starts with the prefix). The oracle's records are a
  third kind of line of its `hybrid` subcommand, `search`, fed by
  `scripts/hybrid-search-corpus.py` into `testdata/golden/hybrid-search.jsonl`
  (`scripts/gen-golden.sh hybrid-search`; TESTING.md section 3): 3,848 records, 55,014
  searches, a record being one DFA and a chain of searches on one cache. The doc example of
  `LazyStateID` (`id.rs:59`, a search loop written with the DFA's primitives) is ported too:
  PORT_MAP.md had it waiting for this task. `too_many_cache_resets_cause_quit` gives Rust's
  offsets (24, 2, 26, 13) exactly. 142 of the 3,848 records, all with `maxclears` or `bytesper`,
  differed from Rust unless the port's capacity was lowered by 16 bytes (P17.3b removed the need): Rust's `stack` Vec at its
  first capacity (4 IDs). That is the stack-capacity term of P17.2, traced and recorded in
  D-031 (the oracle's `mem` field is Rust's `memory_usage` after each search). Not pinned by any
  test: a reverse `search_finish` after `eoi_rev` instead of before it, and `search_start` at the
  prefilter's candidate (no oracle record has a prefilter); TESTING.md says what was tried.
- Done when: `lake test -- automata-hybrid` passes with 0 failed and
  - `quit_fwd` (its first assertion; the second is an overlapping search), `quit_rev` and
    `unicode_word_implicitly_works` of `tests/hybrid/api.rs` and `heuristic_unicode_reverse`
    of `dfa.rs` are ported; `too_many_cache_resets_cause_quit` is ported with its four
    non-overlapping searches on one cache: ASCII gives up at 24, beta at 2, reset,
    beta at 26, ASCII at 13. An offset that differs has to be traced to the stack-capacity term of P17.2 (print
    both memory counts through the oracle), and is then recorded in D-031 with them; the
    test's own comment says the offsets are no API guarantee (`api.rs:9-23`);
  - the doc examples of `try_search_fwd` and `try_search_rev` (`:486-584`, `:643-785`), of
    `unicode_word_boundary` and `quit` (`:3244-3290`, `:3341-3365`), of `cache_capacity`
    (`\p{L}{1000}`: a build error at the default capacity, a match at 100 MB; `:3493-3519`)
    and of `minimum_cache_clear_count` (`:3608-3680`) hold;
  - for every line of `scripts/dfa-corpus.txt` that both engines build, and at least 12
    haystacks each (the ones of `dfa-search-corpus.py`), `try_search_fwd` and
    `try_search_rev` of the lazy DFA equal those of the dense DFA of the same options
    (P16.1, an in-tree oracle), result or error text, over the whole haystack, every start
    to the end, 0 to every end, anchored and not, earliest and not; the same again with a
    window; and at `cap=0 skipcheck` the results still agree;
  - add Rust oracle records from actual forward and reverse searches. Compare a miss, a
    half-match (pattern ID and offset), or a structured error (kind, byte/mode and offset
    as applicable). Cover an interior span with context on both sides, an empty span inside
    a multibyte encoding, and a quit byte just outside each edge. Include a window origin
    strictly before the span start. Search the corresponding Rust slice with translated span
    and rebase result/error offsets. At an interior end use the following byte; at an interior
    start reverse search uses the preceding byte, reporting quit at `start - 1` or give-up
    at `start`. Exercise both reverse outcomes. A P17.2 walk ending in EOI cannot check this;
  - with a prefilter from the pattern's prefix literals (`Prefilter.prefixes`) and
    `specialize_start_states`, the forward search equals the search without one on at least
    30 patterns, 6 of them with look-around in the prefix (`\bfoo`, `(?m)^foo`). Exercise an
    initial candidate at the current byte and an in-loop candidate on a start-state self-loop.

### P17.3b `[x]` Lazy DFA: model the determinizer stack's capacity (PR-13, accepted as A-23)
- Depends on: P17.3
- Rust: `hybrid/dfa.rs`: `Cache::memory_usage` (`:2021-2038`, the term `stack.capacity() * ID_SIZE`),
  `cache_next_state` (`:2119`) and `cache_start_one` (`:2211`), which pass `&mut self.cache.stack`;
  `util/determinize/mod.rs`: `next` (`:90`) and `epsilon_closure` (`:366`), the only places the
  stack grows (`push`, `extend` of `alternates[1..].iter().rev()`); std's `Vec` growth
  (`RawVec::grow_amortized`: a full `Vec` doubles, an empty one gets `MIN_NON_ZERO_CAP` = 4 for
  4-byte elements, and `extend` of a `TrustedLen` iterator calls `reserve(additional)`, which
  grows to `max(2 * cap, len + additional)`, at least 4).
- Lean: `Util/Determinize.lean` gains a `Stack` (the elements and the capacity a `Vec` would
  have) in place of the `Array StateID` that `epsilonClosure` and `next` take and return, with
  `push`, `extend` and `pop` that apply that rule; the dense DFA's two call sites thread it and
  ignore the capacity (its behaviour is unchanged). `Hybrid/Dfa.lean`'s `Cache` keeps the
  capacity (`stackCapacity`, 0 in a new cache, kept by a clear and by `reset`, as Rust's `stack`
  is), `cacheNextState` and `cacheStartOne` put it back before the capacity check, and
  `Cache.memoryUsage` adds `stackCapacity * ID_SIZE`. The scratch builder's term stays out (it
  is not in the cache when the check is made). The `-- ponytail:` note on `Cache.memoryUsage`
  goes; D-031's "one approximation" becomes one for the scratch builder only.
- Done (session 152). Where it differs from the text above: the growth rule is std's exactly, which is
  not the power of two PR-13's text said (`extend` reserves its length when that is more than a
  doubling: 13 for a 13-way union); the rule is checked against a real `Vec` through a new oracle
  subcommand, `stack` (`scripts/stack-corpus.py`, `testdata/golden/stack.jsonl`, 430 operation
  sequences; `Tests/AutomataDeterminize.lean`, suite `automata-determinize`). `hybrid-search.jsonl`
  is 5,818 records and 62,894 searches (section 9 is the capacity sweep: the first draft used
  patterns that never made the stack pass 4, because the Thompson compiler turns an alternation
  of plain literals into sparse transitions, and its wrong-rule mutations all passed; the sweep
  now uses `(?i)` alternations of 13, 20 and 60 words and sets of 30 and 100 patterns, whose
  stack capacities are 13, 20, 38, 60, 118, 30 and 100). With no allowance every record agrees,
  and the 99 walks of `hybrid-walk.jsonl` that cleared or gave up agree ID for ID (P17.2
  compared their kinds). Wrong rules fail records: doubling only 200, power-of-two rounding
  149, exact fit without doubling 129, no stack term 597. P17.2's `reset` test now expects the
  stack's capacity to survive a reset, as Rust's does.
- Done when: `lake test -- automata-hybrid` passes with 0 failed and
  - all of `hybrid-search.jsonl` agrees with Rust, answers and clear counts, and the test's
    16-byte allowance (`stackTerms`, `explained`) is gone: a record that differs fails;
  - a new section of that file sweeps the cache capacity over patterns whose closures go deeper
    than four states (wide unions, `a|b|...`, nested repetition) with `maxclears=0`, forward and
    reverse, so that Rust's own stack capacities of 8, 16 or more fall on the edge of a clear
    (at least 400 records), and they agree; a deliberately wrong growth rule (doubling only)
    makes some of them fail;
  - unit tests of the growth rule against the std values listed above (the `push` sequence 0, 4,
    8, 16; `extend` from empty by 10 gives 10; `extend` that fits gives no growth) and that
    `memoryUsage` counts it, that a clear and a `reset` keep it, and that a new cache has 0;
  - the walks of `hybrid-walk.jsonl` whose cache cleared agree ID for ID with Rust if they now
    can (P17.2 compared their kinds only): the test compares IDs for every walk that agrees and
    PROGRESS.md names any that does not and why;
  - `automata-dfa`, `automata-determinize` and `regex` (the dense engines) are unchanged.

### P17.4 `[x]` Lazy DFA: the two-DFA regex and the regex suite
- Depends on: P17.3, P14.1
- Rust: `hybrid/regex.rs` (all, 250 code lines); `tests/hybrid/suite.rs`
- Lean: `Hybrid/Regex.lean`: `Regex` (`forward`, `reverse`), its `Cache` (two lazy caches),
  `Builder` (`build_many` as `:788-805`: the reverse DFA with `MatchKind.all`, no prefilter,
  start states not specialised, from the reverse NFA; `build_from_dfas`; `syntax`,
  `thompson`, `dfa`), `try_search` (`:442-505`, with its two early returns: an empty match
  at the search's start, and an anchored search), `is_match`, `find`, `find_iter` over
  `Util/Iter.lean`, `reset_cache`, `pattern_len`. For the reverse search clone the original
  input, narrow its span to `input.start..end`, anchor with `yes` and set `earliest := false`.
  Return the forward pattern ID. Expose a fallible iteration step via `Searcher.tryAdvance`
  with `ExceptT MatchError (StateM Cache)`. A quit or give-up ends iteration with its error
  and updated cache. Exercise Rust's convenience examples on their successful inputs.
- Regex suite: `Tests/RegexSuite.lean` gets one engine per Rust test, named `hybrid-<test>`
  and built as `tests/hybrid/suite.rs` builds it (`configure_regex_builder`, `:244-267`:
  the test's match kind and `unicode_word_boundary` on; expansions `is_match` and `find`):
  `hybrid-default`, `hybrid-prefilter` (a prefilter from the prefix literals, `:37-60`),
  `hybrid-starts_for_each_pattern`, `hybrid-specialize_start_states`,
  `hybrid-no_byte_classes`, `hybrid-no_cache_clearing` (`minimum_cache_clear_count` 0: a
  clear is a failure) and `hybrid-min_cache_capacity` (`cache_capacity` 0 with
  `skip_cache_capacity_check`: the engine that clears and saves states). Each compiled regex
  keeps one cache for all its expansions, as the Rust `compiler` does (`:164-192`).
  The current `CompiledRegex.compiled` callback is pure. Extend the test runner to run
  a hybrid test's ordered expansions together, threading one cache through them and
  returning one outcome per expansion. Keep existing engines on their current callback. Skips, each counted: overlapping
  tests and the `which` expansion (as for the PikeVM), a test with a Unicode word boundary
  on a haystack that is not ASCII (`:176-182`), and
  `expensive/regression-many-repeat-no-stack-overflow` for every engine but
  `hybrid-min_cache_capacity` (Rust's blacklist: it exceeds the default capacity). Not
  ported: `nfa_shrink` (`range_trie.rs`, D-024).
- Done (session 153). Where it differs from the text above: `Regex.M ε` is `ExceptT ε (StateM Regex.Cache)`, the
  monad every fallible operation of the regex runs in (`LazyM`, the DFA's, runs on one half of the pair of caches);
  `is_match`, `find` and `FindMatches.next` return their error in it (as `Dfa/Regex.lean` does). The tests are their own
  suite, `automata-hybrid-regex` (`Tests/AutomataHybridRegex.lean`), which `lake test -- automata-hybrid` runs with
  `automata-hybrid` (a name that starts with the prefix). The oracle's records are a fourth kind of line of its
  `hybrid` subcommand, `regex`, fed by `scripts/hybrid-regex-corpus.py` into `testdata/golden/hybrid-regex.jsonl`
  (`scripts/gen-golden.sh hybrid-regex`; TESTING.md section 3): 3,714 records, 49,176 searches. The regex suite's engines
  expand a test into `is_match`, `find` and `which` as Rust's `EXPANSIONS` do (the `which` expansion of a standard search
  is a counted skip), and a regex runs its expansions together on one cache through `CompiledRegex.compiledAll`; Rust's
  runner compiles once for each expansion, so its cache is new for each: the one cache is the stricter test this text
  asks for, and TESTING.md section 2 says so. `Regex::try_search` has no doc example of its own: the example of the
  `Regex` type (a quit byte, `MatchError::quit(b'\n', 3)`) is a `try_search` and is the one ported.
- Done when: `lake test -- regex` passes with 0 failed for the seven engines, each running
  at least 1,000 tests, the counts in PROGRESS.md, and a test left out for run time named
  there; `automata-hybrid` passes with the doc examples of `hybrid/mod.rs` (`:23-63`) and of
  `Regex::is_match`, `find`, `find_iter`, `try_search` and `Cache::reset`; all 200 fixed-seed pairs built with
  no quit bytes or give-up policy complete with the PikeVM's leftmost-first match sequence.
  Separate fallible fixtures assert the exact quit or give-up and the matches yielded before
  it. Compare earliest search with the Rust hybrid on an ambiguous match start in a nonzero
  window and on competing patterns. Check both bounds and the winning pattern ID.

### P17.6 A cache that outlives one search: split into P17.6a and P17.6b (PR-12, accepted as A-22)

Listed here, before P17.5, because P17.5 needs it (session 149, continued; ids kept, as
P11.4b and P12.10b were). Neither task needs P17.1 to P17.4 and they touch other files
(`Leangrep/Matcher.lean`, the searcher, the printers, `Core/Search.lean` against
`Leangrep/RegexAutomata/Hybrid/`), so they may run at the same time as those in a separate
worktree; only the `.md` files are shared.

What Rust does: `meta::Regex` owns a pool of caches (`meta/regex.rs:32-39`, `:251`), and
each search takes one from it (`search`, `:919-927`; `search_half`, `:977-985`). grep-regex's
`RegexMatcher` calls those searches (`crates/regex/src/matcher.rs`), and the searcher and
the printers share the matcher by reference, so one cache serves every call of a thread.
The pure core has no place for a pool (D-005, part 1: no `unsafe`, no FFI). What the port
does instead: the cache is a value the caller holds and passes, as the searcher already
does with its line buffer (`searchPath matcher path sink lineBuffer` returns the buffer,
P10R.3). This is a Lean-specific difference from the Rust structure: say so in each
module's header (rule 5).

### P17.6a `[x]` `Matcher` carries a cache
- Depends on: nothing in this phase (P12.8b)
- Rust: `ripgrep/crates/matcher/src/lib.rs` (the `Matcher` trait and its provided methods);
  `ripgrep/crates/regex/src/matcher.rs`; `meta/regex.rs` (the pool, above)
- Lean: `Leangrep/Matcher.lean`, `Leangrep/GrepRegex/Matcher.lean`, and every caller, changed
  only as far as it must be to compile.
  - `Matcher` gains a fourth parameter, the cache type (an `outParam`, as `Caps` and `Err`),
    and `newCache : M → Cache`. The six methods that search take the cache and return it
    beside their result: `findAt`, `capturesAt`, `shortestMatchAt`, `findCandidateLine`,
    `findWindow`, `findCandidateLineWindow` (the defaults of the last four pass it on). The
    methods that only describe the matcher do not change. The cache belongs to the matcher
    value that created it. Recreate it when switching matchers, even of the same type.
    Return the updated cache beside the `Except` on matcher errors too.
  - The functions built on them (`find`, `tryFindIterAt`, `findIterAt`, `tryCapturesIterAt`,
    `capturesIterAt`, `replace`, `replaceWithCapturesAt`, `isMatchAt`, `isMatch`,
    `shortestMatch` and the variants without `At`) thread it through their loops and return
    it.
  - `RegexMatcher`'s cache holds a `Meta.Cache` for `regex` and one for `fastLineRegex` when
    there is one, each from the regex's `createCache`. The instance calls `searchWith`,
    `searchHalfWith` and `searchCapturesWith` (`Meta/Regex.lean`), which exist; no plain
    `Meta.Regex` search is left in it. `RegexAutomata/Api.lean` does not change.
  - A matcher without state uses `Unit`: the test matchers `Lit` and `Substr`, and the
    searcher tests' `RegexMatcher` (`Tests/SearcherUtil.lean`, over a `Meta.Regex`), which
    may keep its plain searches.
  - The callers (the searcher's core, `Printer/Util.lean`, the three sinks) are not threaded
    yet: each call site passes `Matcher.newCache` and drops what comes back, marked
    `-- ponytail: a new cache per call, P17.6b threads it`. Measure the combined change in P17.6b.
- Done when: `lake test` passes with 0 failed and no count lower than before;
  `scripts/difftest.sh` passes unchanged; a new test in `matcher` with a counting matcher
  (its cache is the number of searches made on it) checks that `findIter`, `capturesIter`,
  `replace` and `isMatch` each return a cache that counts every search they made; a new test
  in `grep-regex` that a second `findAt` on the cache the first returned gives the same match
  as on a new cache, for 50 fixed-seed pairs. Separately assert that the fixture built a
  `fastLineRegex`, then alternate `findCandidateLineWindow`, `findAt` and `capturesAt` on
  one returned cache, comparing each with a fresh-cache call. Include a candidate that
  the main regex rejects. Check the counting matcher returns its increment on error.
  The number of `ponytail:` markers this task added (`grep -rn 'P17.6b threads it' Leangrep`) is in
  PROGRESS.md (P17.6b removes them all).
- Done (session 154): `lake build` ok; `lake test` 55 suites, 522,843 passed, 0 failed, 13,007 skipped
  (+1,713 passed, no count lower); `scripts/difftest.sh` 26 + 2730 passed, unchanged; `scripts/lint.sh`
  `lint: ok`. The counting-matcher tests are `counting` in `Tests/Matcher.lean` (suite `matcher`), the
  cache tests `matcherCacheReuse` and `matcherCacheMixed` in `Tests/GrepRegex.lean` (suite `grep-regex`).
  Markers added: 6 (listed in PROGRESS.md session 154). `Searcher/Api.lean` and `Printer/Api.lean`
  changed by the binder `Cache` only.

### P17.6b `[x]` The searcher, the printers and the search worker keep the cache
- Depends on: P17.6a
- Rust: `ripgrep/crates/searcher/src/searcher/{mod,core,glue}.rs`,
  `ripgrep/crates/printer/src/{standard,summary,json,util}.rs`,
  `ripgrep/crates/core/search.rs` (none of them holds a cache: the pool does)
- Lean:
  - `Searcher/Core.lean`: `Core` holds the cache beside the matcher; `isMatch`,
    `shortestMatch`, `find` and the fast path's `findCandidateLineWindow` take it out of the
    state for the call and put the returned one back (out first, so that the call is its
    only owner: P12.3's lesson). `Searcher/Glue.lean` and `Searcher/Searcher.lean` pass it
    in and hand it back.
  - `Searcher/Api.lean` (the accepted change): `searchSlice` and `searchReader` take the
    matcher's cache and return it with the sink. `searchPath` and `searchReaderWith` return
    it beside the line buffer.
  - `Printer/Api.lean` (the accepted change): `sink` and `sinkWithPath` take the cache; the
    sink keeps it for its own searches (`findIterAtInContext`, the replacer, `Printer/Util.lean`)
    and has it as a field the caller reads back after the search, as it reads the printer.
    The searcher's cache and the sink's are two values (Rust's one pool serves both; the
    `Sink` class has no way to pass one along, and it stays as it is).
  - `Core/Search.lean`: `SearchWorker` holds both caches, made once by `newCache`, and
    `searchWith` stores what each file's search returns. Transfer both caches out of the
    worker before constructing the sink or reader closure. Avoid retaining the original
    worker, sink or another cache reference across a write, including in the directory
    driver's error-recovery branch (see the line-buffer ownership note in `Core/Search.lean`).
    Return a usable worker on a recoverable file error. Where an IO error loses the
    in-flight cache, recreate that cache for the same matcher. Preserve the existing error,
    exit status and printer handling for output already drained; never replay that output.
  - Not covered (PR-12): globset's regex strategy, which calls `meta` once per path through
    `Globset/Api.lean`.
- Done when: `lake test` and `scripts/difftest.sh` pass with 0 failed and no case changed;
  no `ponytail:` marker of P17.6a is left; with the counting matcher of P17.6a, a test for
  each of the fast path, the slow path, the multi-line path and one printer sink that the
  cache handed back counts every search of the run. Test the concrete worker with its real
  `RegexMatcher` on successive files. Inject a recoverable read error after output has been
  drained between two successful files. Check output order, error reporting, exit status
  and the next file's matches. Verify DFA reuse and copying under growth in P17.5.
  Run `scripts/bench.sh -n 3 -t 300`, every case `ok`, against the commit before P17.6a: no case more than 10% slower, or 5 ms for a
  case under 50 ms; the matrix in PROGRESS.md; the Performance note "A new cache per `meta`
  search" closed or saying what is left.
- Done (session 155): `lake build` ok; `lake test` 57 suites, 523,054 passed, 0 failed, 13,007
  skipped (+211, the two new suites; no suite's count lower); `scripts/difftest.sh` 26 + 2730
  passed, unchanged; `scripts/lint.sh` `lint: ok`; `grep -rn 'P17.6b threads it' Leangrep` empty.
  Tests: suite `searcher-cache` (`Tests/SearcherCache.lean`: the counting matcher through the
  fast, slow and multi-line paths of both entry points, the three sinks, and a matcher that
  notices a shared cache) and `search-worker` (`Tests/SearchWorker.lean`: the concrete worker on
  successive files, identity and ownership of the caches, a read error injected through
  `Core.main`'s `step`). `scripts/bench.sh -n 3 -t 300` on the tree of `a588b5d` against the binary of
  `64203a0`: 45 cases `ok` in both, none over the rule (worst: `one_alternate` 1.042, +4 ms of
  a 9.6 ms allowance; `one_every_line` 0.852). Matrix and mutation checks in PROGRESS.md session 155.
  The signatures of `Searcher/Api.lean` and `Printer/Api.lean` changed as listed above, plus
  the cache type as a second parameter of `PrinterSink` and `PrinterApi.cache` (the read-back
  accessor); `Core.main`, `run` and `search` take an optional `step` (a test seam).

### P17.5 `[x]` `meta`: the lazy DFA in `Core`
- Depends on: P17.4, P17.6b
- Rust: `meta/wrappers.rs`: `Hybrid`, `HybridEngine` (`:509-750`: `new` `:547-624`,
  `try_search`, `try_search_half_fwd`, `try_search_half_rev`), `HybridCache` (`:753-797`);
  `meta/strategy.rs`: `Core` (`:443-453`, `new` `:455-548`, `try_search_mayfail` `:550`,
  `create_cache` `:673`, `reset_cache` `:685`, `search` `:706`, `search_half` `:733`,
  `is_match` `:765`, `search_slots` `:796-861`); `meta/error.rs`: `RetryFailError` and its
  `From<MatchError>`; `meta/regex.rs`: `Cache` (`:2357`)
- Lean: `Meta/Strategy.lean`, `Meta/Error.lean`; the doc comments of `hybrid`,
  `hybridCacheCapacity` and `byteClasses` in `RegexAutomata/Api.lean` (they stop saying
  "ignored"; no field or signature changes).
  - `Core` gains `hybrid : Option Hybrid.Regex`, built when `info.config.hybrid` with the
    configuration of `wrappers.rs:558-587`: the regex's match kind, `Core`'s prefilter,
    `starts_for_each_pattern`, the configured `byte_classes`, `unicode_word_boundary`,
    `specialize_start_states` when there is a prefilter, `cache_capacity` from
    `hybridCacheCapacity`, no skipping of the capacity check, `minimum_cache_clear_count` 3,
    `minimum_bytes_per_state` 10; the reverse DFA with `MatchKind.all`, no prefilter, start
    states not specialised. A build error gives `none` (`:588-612`).
  - `Meta.Cache` gains `hybrid : Option Hybrid.Regex.Cache`; `createCache` and `resetCache`
    as Rust; `Pre`'s cache has none.
  - `search`, `search_half` and `is_match` try the lazy DFA and run the `*Nofail` search on a
    quit or a give-up (`RetryFailError`) using the original input and the updated cache.
    Half searches and existence checks use only the forward cache. The other two
    `MatchError` kinds cannot occur here (`-- unreachable:` as Rust). `search_slots`: without explicit groups asked, `search`;
    otherwise distinguish all four outcomes of `try_search_mayfail`. An absent engine or
    retryable failure runs capture search on the original input. A definitive miss returns
    immediately. On a match, clone the input, narrow its span to the match and anchor the
    capture search to the winning pattern, preserving the backing bytes and window origin.
  - Not ported (D-031): `wrappers::DFA`, so the lazy DFA also serves the small regexes rg
    gives a dense DFA (`Core::new` skips the lazy DFA when a dense one was built, `strategy.rs:526-531`);
    `try_which_overlapping_matches`. grep-regex and globset already pass their capacities
    (`GrepRegex/Config.lean:90`, `Globset/Glob.lean:412`).
  - Whose cache it is. Since P17.6b the searcher and the printers keep `RegexMatcher`'s
    `Meta.Cache` from call to call and from file to file, each with its own forward and reverse
    tables where hybrid was built. D-031 measured a bare transition walk on `one.txt`
    (0.16 s kept, 28.9 s dropped every line); the CLI targets below include match handling. `Meta.Regex`'s plain searches still make a new cache
    (`Meta/Regex.lean`); their callers are tests and globset, which searches one regex per
    path. If a `walk_*` bench case is slower for that reason, globset builds its regexes
    with `hybrid` off (`Globset/Glob.lean:412`), a recorded difference from rg, whose
    globset has the lazy DFA (D-031); log it (rule 5). A threshold on the haystack's length
    is not in the reference: it needs a proposal.
- Done when:
  - `lake test` passes with 0 failed: the `meta` engine of the regex suite and
    `automata-meta` now run through the lazy DFA, and a new check in `automata-meta` compares
    `search`, `search_half`, `is_match` and `search_captures` with `hybrid` on and off on at
    least 300 fixed-seed pairs, among them patterns with a Unicode word boundary on
    haystacks that are not ASCII (the quit path), a capacity of 0 (no lazy DFA) and windows;
  - `scripts/difftest.sh` passes with 0 failed and no case file changed except additions:
    `--dfa-size-limit` with a value below the minimum capacity, one a little above it for
    a pattern and haystack that force cache clearing,
    and `-w` on a file that is not ASCII. Derive the boundary from the actual grep-regex
    configuration and both NFA minima. Confirm the build and clear outcomes in the engine
    tests. Update SCOPE.md to describe the capacity per lazy DFA cache. For the port's
    supported Core searches, changing capacity preserves CLI results through fallback.
    Retain D-022's documented differences in rg strategies and visible match bounds;
  - `scripts/bench.sh -n 3 -t 300`, every case `ok`. Compare on the same machine and
    corpus with both the binary before P17.5 and the baseline before P17.6a:
    `one_no_literal` at most 0.8 s (2.71), `tree_no_literal` at most 0.9 s (2.86),
    `tree_unicode_greek` at most 0.8 s (1.37) (session 147 timed a dense DFA's search loop
    at 0.43 to 0.48 s on `one.txt`; the lazy one should be near it); no case more than 10%
    slower, or 5 ms for a case under 50 ms (the prefilter cases, `one_every_line`,
    `one_dense`, `one_dense_captures`, `one_unicode_boundary` and the `walk_*` cases are the
    ones at risk). Record binary hashes, raw timings and best-of-three for each. If the
    verdict depends on which repeat is used, or a walk case would trigger disabling hybrid
    for globset, rerun that case in three paired batches, alternating binary order. Use the
    median of the three batch bests per binary for that decision and confirm the cause with
    a profile before changing globset. If the rule cannot be met, leave P17.5 open and
    record the cases and profiles in DECISIONS.md for a decision;
  - use test-only observations of dispatch and cache activity. Require a successful hybrid
    build, positive transition misses on the first search, and zero misses on an identical
    search using the returned matcher cache, with enough capacity for zero clears. Observe
    a capacity refusal, a successful clear, a quit and a give-up. Force a forward failure
    and a reverse failure after forward success; observe the PikeVM retry on the original
    input and compare its answer with hybrid disabled. For captures, cover all four outcomes
    above, including competing patterns and a boundary assertion that would change on a
    sliced haystack. Assert half-search and is-match leave the reverse cache untouched;
  - profile a real worker with warmed tables across many short files that introduce new
    transitions. Check the first miss in each file for whole-table copying. Record peak RSS
    and table occupancy (states, transitions and clears per active cache) under forced growth,
    including a printer doing match searches. Distinguish searcher and sink, forward and
    reverse, and the optional candidate regex. The Rust-compatible capacity calculation
    controls eviction; total worker memory also depends on Lean storage and retained tables;
  - PROGRESS.md has the matrix before and after, and the Performance note "No selective
    literal" is updated; D-006 says what `meta` runs.

- **Done in session 156** (2026-11-23). Every clause is met; PROGRESS.md session 156 holds the evidence.
  - `lake test`: 57 suites, 524,954 passed, 0 failed, 13,007 skipped (skips unchanged; `regex` 38,637 and 12,961). `automata-meta`
    gained the dispatch, fallback, capture-outcome and 330-pair checks (`Tests/AutomataMetaHybrid.lean`); `search-worker` the copy check and growth
    profile (`Tests/SearchWorkerLazy.lean`).
  - `scripts/difftest.sh`: 2,762 passed (2,730 + the 32 cases of `later-dfa.sh`, with `testdata/fixtures/dfa/`), no case changed; the boundary
    (2,815 / 2,816 / 3,520 for the test pattern) is derived from `HiArgs`' matcher in `cliBoundaryTests`. SCOPE.md says the capacity is per lazy DFA cache.
  - `scripts/bench.sh -n 3 -t 300`, 45 cases `ok` for the three binaries: `one_no_literal` 149 ms, `tree_no_literal` 180, `tree_unicode_greek` 120.
    No case over the rule against the pre-P17.6a binary; against the pre-P17.5 binary `one_dense_captures` is 172 against 155 ms in the
    best of three (+11.0%) and 169 against 159 (+6.3%) in the medians of three paired batches, which the clause makes the verdict.
    Globset: its regexes have `hybrid := false` (profile: 75% of `walk_ignore_rules` in determinization on a new cache per path; a recorded difference from rg).
  - Dispatch is read from the caches (`Hybrid.Cache.misses`, `Meta.Cache.nofail`): misses on the first search, none on the second; a capacity refusal, a
    clear, a quit and a give-up; a natural reverse failure after a forward success. Peak RSS and occupancy per cache are in PROGRESS.md; no copy was found.
  - Outside the files the task listed, for speed and with no change of behaviour: the loops of `Hybrid/Search.lean` and `Hybrid/Regex.lean`'s
    `try_search` (the lazy DFA was slower than the PikeVM on short matches otherwise).

## Phase 13: proofs

Planned in session 158 from the user's request (DECISIONS.md A-24: PR-14 accepted). PR-14 has the
ranking and the evidence; PROGRESS.md session 158 has the measurements. This phase proves
properties of code that ships, and uses each proof to replace a hot path by a faster one that is
proved equal. The proofs live in a second library, `LeangrepProofs`, that nothing else imports
(D-020 as amended), so the `leangrep` binary changes only when a task changes the port.

Read this introduction before any task of the phase. Every Lean block below was typechecked
against the tree at `22b5a99` with Lean v4.35.0, and every statement of P13.3 to P13.11 was also
**run** against the code on small inputs before it was written here (0 mismatches; the runs are
named in the tasks). The same text, as files that compile, is kept outside the repository in
`/home/semar/.cache/leangrep-baselines/phase13-roadmap/` (`plan/PlanStatements.lean`, `pat/`,
`proto/`, `falsify/`, `count/`); it is evidence, not a dependency: the tasks need only this file.
P13.17 to P13.21, and the present text of P13.15 and P13.16, were written in session 159 (PR-15,
A-25) against the tree at `23d281f`: every Lean block of those tasks was typechecked, every
statement was run (the tasks give the counts), and the port code of P13.18 and P13.20 was built
in a scratch worktree, where `lake test`, `scripts/difftest.sh` and the benchmark gate passed.
The same text as files is in `/home/semar/.cache/leangrep-baselines/phase13-four/plan/`; again
evidence, not a dependency.
A code block below is indented with the list it stands in: remove that indentation when pasting.
In a block, `:= by sorry` stands for the proof the task is to write; a block that a task says
"compiled" or "compile as printed" has its proofs. Nothing with `sorry` is committed (rule 4).

### Rules for every task of this phase

1. **The statements are fixed.** A task prints its specification (`def`, `structure`) and its
   theorem statements. Paste them as printed. Changing one (a hypothesis added, a conclusion
   weakened, a definition of the specification edited) is a redesign: write the proposal in
   DECISIONS.md part 3 first (CLAUDE.md rule 4). You may add helper lemmas freely.
2. **If a statement turns out false, stop.** Do not change the statement and do not change the
   port to make it true. Write the counterexample (the inputs, what the code returns, what the
   statement says) in PROGRESS.md and as a proposal in DECISIONS.md part 3. A false statement
   means either a bug in the port (as P13.1's) or a wrong specification; the user decides which.
3. **Run before proving.** Each task says which executable check to add to which suite. Add it
   and see it pass (`lake test -- NAME`) before spending time on the proof.
4. **No unfinished proof is committed.** `scripts/lint.sh` rejects `sorry` in every `.lean` file,
   and from P13.2 it also rejects `admit`, `axiom`, `native_decide`, `partial`, `opaque`,
   `unsafe` and `implemented_by` in `LeangrepProofs`. If the task is bigger than the session,
   commit the lemmas that are proved, split the task here (rule 7: P13.4 becomes P13.4a and
   P13.4b, each with its own "done when"), and log the rest. A theorem that is not proved is not
   in the file.
5. **Each theorem a "done when" line names gets an axiom guard** right after it, so that the
   build fails if the proof ever depends on anything else:
   ```lean
   /-- info: 'Leangrep.AhoCorasick.Packed.findAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
   #guard_msgs in
   #print axioms findAt_spec
   ```
   Write what Lean prints. Only `propext`, `Classical.choice` and `Quot.sound` may appear (a
   theorem may need fewer, or print "does not depend on any axioms"). `sorryAx` or
   `Lean.ofReduceBool` there means the proof is not finished.
   *History: there was one exception until P13.21, session 194* (A-25, the user's answer to Q-24).
   `bv_decide` was allowed in one module, `LeangrepProofs/BitMask.lean` (namespace
   `Leangrep.Proofs.BitMask`), for lemmas about `UInt8` and `UInt32` masks and shifts that say
   nothing about the port; it gave each lemma an axiom of its own
   (`Leangrep.Proofs.BitMask.or_mask_lt._native.bv_decide.ax_1_5`), and a guard could list such
   axioms after the three. P13.21 proved the lemmas by hand and removed the exception: now a guard
   lists at most the three, and `scripts/lint.sh` rejects the word `bv_decide` anywhere in
   `LeangrepProofs`.
6. **A theorem that stops compiling is a failing test.** When a later change to the port breaks
   a proof, repair the proof or undo the change. Never delete a theorem, comment it out or
   weaken its statement to get the build through.
7. **Changes to the port are only the ones the task lists**: making a named `partial def` total
   (same body, plus `termination_by` and `decreasing_by`), removing `private` from a named
   helper, or the new code a task prints. After any change to a file under `Leangrep/`:
   - before editing, copy the binary: `cp .lake/build/bin/leangrep <scratchpad>/leangrep-base`;
   - after, run all four commands of CLAUDE.md "Build and test";
   - run the benchmark gate the task names: `LEANGREP=<scratchpad>/leangrep-base scripts/bench.sh
     -n 5 -t 300 CASES` and `scripts/bench.sh -n 5 -t 300 CASES`, one after the other on a quiet
     machine. Every case must say `ok`. **No case may be more than 8% slower than the base**
     (best of five; session 157 found any single cell good to about 8%). If one is, run three
     paired batches (new, base, base, new, new, base; five runs each) and compare the medians
     of the bests, as session 156 did; still over 8% means not done: find the cause or undo.
   Record both runs' numbers in PROGRESS.md.
8. **Lean core only.** `omega`, `simp`, `grind`, `rw`, `induction`, `cases`, `split`, `constructor`,
   `exact`. There is no `ring`, `linarith`, `norm_num` or `aesop` (those are Mathlib's); `grind`
   proves the `UInt64` ring steps. `bv_decide` (it needs `import Std.Tactic.BVDecide`) was allowed in
   `BitMask.lean` until P13.21, session 194; it is not any more. Adding a dependency to the proof library is a proposal (D-020).
9. A session of this phase ends as every session does (CLAUDE.md rule 9). In PROGRESS.md say
   which theorems were proved (by name), which port definitions changed, and the benchmark numbers.

### The library

```
LeangrepProofs.lean                               root: imports every module below (as Leangrep.lean does)
LeangrepProofs/Basic.lean                         helpers shared by the proofs (P13.2)
LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean  P13.2 to P13.5, P13.7
LeangrepProofs/Memchr.lean                        P13.9, P13.12, P13.28, P13.29
LeangrepProofs/Searcher/Lines.lean                P13.10, P13.11
LeangrepProofs/RegexAutomata/Util/Prefilter.lean  P13.13, P13.22 to P13.27
LeangrepProofs/RegexAutomata/Meta/Strategy.lean   P13.14, P13.30, P13.31
LeangrepProofs/RegexAutomata/Hybrid/Search.lean   P13.32
LeangrepProofs/Globset/Glob.lean                  P13.17 to P13.19, P13.45 to P13.49
LeangrepProofs/Globset.lean                       P13.50 to P13.56 (the glob set; the path of `Leangrep/Globset.lean`)
LeangrepProofs/Ignore/Gitignore.lean              P13.15 (done, session 203)
LeangrepProofs/Ignore/Dir.lean                    P13.15 (done, session 203)
LeangrepProofs/BitMask.lean                       P13.16 (was the one place of `bv_decide`), P13.21 (removed it, session 194)
LeangrepProofs/RegexSyntax/Hir/Interval.lean      P13.16 (negate, single-range lemmas), P13.33 to P13.40
LeangrepProofs/RegexSyntax/Utf8.lean              P13.42 to P13.44 (P13.41 changes the port only)
LeangrepProofs/Core/Search.lean                   P18.2b
LeangrepProofs/Printer/Util.lean                  P18.2d
```

A proof module has the path of the port module it is about. Its declarations go in the port
module's namespace (`namespace Leangrep.AhoCorasick.Packed`), so a theorem about
`RabinKarp.findAt` is `Leangrep.AhoCorasick.Packed.findAt_spec`. Each module starts with a doc
comment that names the port module and lists its main theorems in plain words.

### Proof patterns that work in this toolchain

Found in session 158; use them instead of searching again.

- **A definition made with `termination_by` unfolds one step with `rw [name]`** (not `unfold`,
  not `simp [name]`, which can loop). Prove its properties by induction on the measure, stated
  as `∀ (n : Nat) (args), measure = n → ...`. Example, on `checkBucket.go` (measure
  `bucket.size - i`):
  ```lean
  theorem checkBucket_go_start (rk : RabinKarp) (hash : UInt64) (hay : ByteArray) (pos stop : Nat)
      (bucket : Array (UInt64 × Nat)) (m : Match) : ∀ (n i : Nat), bucket.size - i = n →
      RabinKarp.checkBucket.go rk hash hay pos stop bucket i = some m → m.start = pos := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      rw [RabinKarp.checkBucket.go] at h
      have : ¬ i < bucket.size := by omega
      simp [this] at h
    | succ n ih =>
      intro i hn h
      rw [RabinKarp.checkBucket.go] at h
      have hi : i < bucket.size := by omega
      simp only [hi, dite_true] at h
      split at h
      · simp at h; rw [← h]
      · exact ih (i + 1) (by omega) h
  ```
  In the step, `rw [f] at h`, then `split at h` on each `if` or `match`, `simp at h` where a
  branch is impossible, and the induction hypothesis with `(by omega)` for the measure.
- **A `USize` loop.** `i + 1` does not wrap below a bound (`toNat_succ_of_lt`), a `uget` is the
  `get!` the specifications use (`uget_eq`), and `n.toUSize.toNat = n` for `n < USize.size` is
  `by simp [Nat.toUSize, Nat.mod_eq_of_lt h]` (also `USize.toNat_ofNat_of_lt`). Compare `USize`
  values through `USize.lt_iff_toNat_lt` and `USize.le_iff_toNat_le`, then `omega`. The full
  example is `findByteFrom_spec` in P13.9.
- **A `for x in [0:n] do` loop that only updates one variable is a fold.** Unfold the function
  with `simp only [f, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
  List.forIn_pure_yield_eq_foldl, bind_pure_comp]`; the loop becomes
  `List.foldl g init (List.range' 0 n)`. Then induct on `n` with `List.range'_concat` and
  `List.foldl_append`. The full example is `new_eq` in P13.3. A loop with `break`, `continue`
  or an early `return` does not reduce this way; P13.15 and P13.16 are where that comes up.
- **`Nat.all` is a `∀`** by `nat_all_eq_true` (P13.2; core has only `Nat.all_succ`).
- **Arrays of buckets.** `Array.getElem_modify`, `Array.size_modify`, `Array.toList_push`,
  `List.mem_append`; `xs[i]!` is `xs[i]` under a bound by `getElem!_pos`.
- **`decreasing_by` shows a `let`-bound value by its definition.** If `omega` fails there with a
  counterexample that names the unfolded term, restate the goal first: `show lim.toNat -
  (j + 1).toNat < lim.toNat - i.toNat` (see `findSkipFrom` in P13.6).
- `unusedVariables` warns about a hypothesis used only in `decreasing_by`; that warning is fine.

- **A loop with an early `return` is a `find?`** (session 159). For `for x in xs do if p x then
  return f x` in `Id` over an array: `rw [← Array.forIn_toList]` (and `Array.toList_reverse` for
  `xs.reverse`), then this lemma, whose left side is the form `do` notation gives the loop. It
  compiles as printed; P13.15 prints the proof of `Gitignore.matchedStripped_spec` that uses it:
  ```lean
  theorem forIn_return_find {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
      (forIn (m := Id) l ((none : Option β), ()) fun x _ =>
          if p x = true then pure (ForInStep.done (some (f x), ())) else pure (ForInStep.yield (none, ()))) =
        pure ((l.find? p).map f, ()) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : p a
      · simp [h]
      · simp [h, ih]
  ```
  Use it as `have key := forIn_return_find l p f` with `p` and `f` written out as lambdas, then
  `simp only [key]`: `rw` does not find the pattern by itself. A loop in `Option` or `Except`
  with `guard` or `throw` goes the same way, by induction on the list.
- **A `do` block in `Id` with early `return`s and no loop**: `unfold`, `dsimp only` (it removes
  the `let`s), `generalize` every sub-result the block only inspects, `cases` on each, `rfl`.
  P13.15's `matched_eq_combine` is the example.
- **`while` and `repeat` do not unfold** (`Lean.Loop.forIn` runs on `repeatM`): a goal stops at
  `forIn { } …`. A function with one must become a structural or `termination_by` recursion
  before anything is proved about it, which is a port change a task must name. Known:
  `Globset.Pathutil.rfindByte`, `Parser.parseClass`, `Utf8Compiler.compileFrom`.
- **`ByteArray`.** Core has no `LawfulBEq`, `EquivBEq` or `LawfulHashable` instance for it, and
  `ByteArray.toList` has no lemma to `data.toList`: state things with `p.data.toList` and prove
  equality with `ByteArray.ext`. `String.toUTF8` is `String.toByteArray` by definition;
  `String.toByteArray_push` and `String.toByteArray_append` are in core.
- **Run a statement in the form it is printed in.** In session 159 two statements were keyed on
  an extractor while their run had been keyed on the strategy, and were false; an inductive was
  quoted with the counts of a different program. A check added to a suite must test the very
  hypothesis and conclusion of the statement, on the same definitions.

### What the phase does not plan, and why

- **Two-Way** (`memmem`'s `findSmall`, `findLarge` and the suffix computations): its correctness
  is the critical factorization theorem, weeks of work, and the naive search is already its test
  oracle (`memmem.findNaive`). P13.13 states what a faster literal scan needs from it instead.
- **The lazy DFA against the PikeVM**, and the PikeVM against a semantics of the NFA: a project
  of its own (determinization with match priority, look-around, captures). P13.14 proves only
  the dispatch around them, relative to their agreement, which the oracle suites keep testing.
- **The glob translator** (`tokensToRegex`): needs a semantics of the regex engine. P13.17 to
  P13.20 and P13.15 prove what does not need one: a meaning for the tokens (`Matches`), each
  strategy against it, and the set's bookkeeping. That the glob's regex decides `Matches`
  stays a tested hypothesis (`RegexAgrees`, P13.15).
- **A run of lines sunk as one block** (PR-14 candidate 6): chunk independence is false in
  general (D-005, P10R.3) and the output-heavy cases are allocator-bound; the first gains there
  are engineering, not proofs (PR-14 "Without theorems"). Not a task of this phase.

### Order

File order, which is the order of the three milestones of PR-14 and then the candidates that
open with a task of their own: P13.1 (the bug), P13.2 to P13.8 (the multi-needle search: its
theorems, then the scan they license), P13.9 to P13.12b (`memchr` and lines), P13.13 to P13.16
(one opening task each for the prefilter contracts, `meta`'s dispatch, glob sets, and interval
sets with UTF-8 sequences). Session 195 (A-26): the user answered Q-21 yes, so P13.12 (`memchr` and
`memrchr` through libc) is unblocked, with the user's condition that no theorem breaks; P13.12b (SIMD
for the four other functions, measured first, dropped if no case gains) needs P13.12. Neither changes
a proof. **Nothing waited for the user until session 203**: Q-28 was answered the same session (A-27: PR-18 option A, so P13.33, P13.34
and P13.40 are unblocked, P13.33 with the user's benchmark condition), and Q-19 holds back no Phase 13 task. **Session 203 opened Q-29** (DECISIONS.md PR-19: may
`GlobSet.matchesCandidate` sort with `Array.mergeSort`); **session 212 (A-28): the user answered yes, with a benchmark condition, and asked that this change come last**, so nothing waits
for the user: P13.55 runs after P13.54 as the last port change of the phase (its gate is the user's, as P13.33's was), and P13.56 follows it. P13.9 to P13.11 need only P13.2 and may run before P13.3 to P13.8 if
a session is blocked there; P13.13 to P13.16 need what each names. P13.6 needs P13.2.

Session 203 (P13.15): P13.45 to P13.56 stand directly after P13.15, the tasks it opens, before P13.16. P13.45 to P13.49 (the extractors: a total `rfindByte`, `basenameLiteral_spec`, `ext_spec`, `requiredExt_spec`,
`prefix_spec`, `suffix_spec`) need P13.15, P13.18b and P13.19 and each other as each names, and run in file order; three change the port (P13.45 `rfindByte`, P13.46 and P13.49 the `==` guards of
`Glob.ext` and `Glob.suffix`, which PR-16 left until a proof needed them) and carry a gate. P13.50 (the `ByteArray` instances, two `private` removed) needs nothing before it and may run first. P13.51 to
P13.54 (the loop of `GlobSet.new` as a fold and its ten tables, the tail, what each strategy returns) need P13.50 and, from P13.52 on, the extractor tasks; P13.55 (the sort, a port change with the
user's gate: A-28) runs after P13.54, the last port change; P13.56 is `GlobSet.matchesCandidate_spec` and needs P13.52 to P13.55. P13.21 stays last. **Phase 13 is complete (session 219: P13.56 done).** What stays tested and is not proved: the regex link `RegexAgrees` (a glob's regex, run by the regex engine, decides `GlobMatches`: A-25; it is `hre` of P13.56), Two-Way's agreement with the naive search (`hTW`), the C `memchr` and `memrchr` against their Lean bodies, and `hsz`. Also: the `meta` dispatch theorems (P13.14, P13.30, P13.31) are relative to `Hyp`, `HypHalf`, `HypIsMatch` and `HypSlots` (the lazy DFA agrees with the PikeVM when it answers; the PikeVM's answer does not depend on the cache; the oracle suites test both). Two primary theorems have a scope limit: `GlobSet.matchesCandidate_spec` (P13.56) holds for paths with a file name (`HasName`: a path ending in `..` has none in Rust's basename and extension strategies); `Core.searchSlots_eq_nofail` (P13.31) holds for fresh capture arrays (`GoodSlots`), and a `Captures` reused by `tryCapturesIterAt` (the `-r`/`--json` iteration) is outside it (what callers read there agreed in every run: P13.31's text). Written against the tree at `af33e71`; every Lean block was compiled in a scratch
worktree with the tasks' port changes (the files are in `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.15/`: evidence, not a dependency).

Session 159 (A-25): P13.17 to P13.20, the glob milestone of PR-15, stand after P13.12b and before
P13.13: after the two milestones accepted with PR-14, before the opening tasks. P13.17 to
P13.19 need only P13.2 and the task before each, and may run earlier if a session is blocked
(session 172: P13.18b waited for the user's answer to Q-26, DECISIONS.md PR-16, and so did P13.19 and P13.20 after it; session 195: the answer is yes, option A, A-26, so they are unblocked, in the order P13.18b, P13.19, P13.20);
P13.20 changes what the binary does and needs P13.19 and P13.5 (two of its strategies call
`prefixIds` and `suffixIds`, and the third `prefixIds`). P13.16 no longer needs P13.15 (the route
through a loop with an early `return` is in "Proof patterns"). P13.21 is last.

Session 173 (P13.13): P13.22 to P13.29 stand directly after P13.13, the tasks it opens. P13.22 to P13.25 (one per
`Choice` constructor, `.memchr` being P13.13's own) need only P13.13 and each other's file, so run them in file
order; P13.26 and P13.27 (the assembled theorems) need all four (session 195: the user's answer to Q-27, DECISIONS.md
PR-17, is yes, option A, A-26, so they are unblocked: P13.22 to P13.25 are done). P13.28 and P13.29 (the packed pair
inside Two-Way) need only P13.9 and P13.28; P13.28 changes the port (`Prefilter.find` total) and has a benchmark gate.

Session 180 (P13.14): P13.30 to P13.32 stand directly after P13.14, the tasks it opens. P13.30 (`searchHalf` and `isMatch`) and
P13.31 (`searchSlots`) need P13.14 (they extend its file and use its `coreCases`) and run in file order; they change no
port code. P13.32 (the scan loop) needs only P13.2, changes the port (`scanFwd` total, `scanFwdFast`, one call in `fwdLoop`)
and has a benchmark gate; it is independent of the other three and may run first. They were written against the tree at
`003b7de`: every Lean block was typechecked, the statements of P13.30 and P13.31 and the equality of P13.32 were run (the
tasks give the counts), and the port change of P13.32 was built in a scratch worktree (`lake build`, `lake test`,
`scripts/difftest.sh`, `scripts/lint.sh`, the gate); the files are in
`/home/semar/.cache/leangrep-baselines/phase13-orca/p13.14/` (evidence, not a dependency). The 1,642 fixed-seed comparisons of
`automata-meta` that P13.14's text mentions compare whole `Regex`es with the lazy DFA on and off, not `Core.search` with
`Core.searchNofail` on one cache: the check of the printed form is `searchEqNofail` (3,000 comparisons), with `coreCases`,
which P13.30 and P13.31 use.

Session 184 (P13.16): P13.33 to P13.44 stand directly after P13.16, the tasks it opens, before P13.21. P13.33 to P13.40 are the
interval-set operations. **P13.33 swaps `Array.qsort` for `Array.mergeSort`** in `canonicalize` (DECISIONS.md PR-18: `qsort` has no lemma in core; the swap is a change
rule 7 does not list, and it waited for the user's answer to Q-28; session 195: the user asked two questions, A-26, then answered yes, A-27, with a
benchmark condition that P13.33's gate carries), so P13.33 is unblocked, and so are P13.34 (`union`) and P13.40 (`caseFoldSimple`), which need it. P13.35 (`canonB_ext`), P13.36 (`push`), P13.37 (`intersect`), P13.38 (`difference`, needs
P13.37's loop lemma, may split) and P13.39 (the shape of `negate`) need only P13.16 and the task before each as named: run them in file order. P13.41
to P13.44 are the UTF-8 sequences, in order: P13.41 (`next` and `toArray` total, a port change with a gate; its mask facts may be split off as
P13.41a), P13.42 (shape, first and last sequence, `toArray_ordered`), P13.43 (`toArray_accepts_iff`, `byte_covered`), P13.44
(`classSequences_ordered`); they need P13.16 and P13.41 and each other, not P13.33 to P13.40. P13.21 stays last, after P13.44.
Every Lean statement of the twelve tasks was typechecked against the tree of session 184 (`Stmts.lean` and `Stmts2.lean`, the second against the
total `next` of P13.41), the interval statements and the UTF-8 facts were run (suites `syntax-interval` and `syntax-utf8`, counts in the tasks),
and the port code was compiled (P13.33's `mergeSort` against `qsort` on 40,000 sets, P13.41's total `next` against the partial one on 20,000 stacks);
the files are in `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.16/` (evidence, not a dependency). Findings that shaped the tasks:
the scalar-value twin of `canonB_ext` is false without `¬ GapPair` (P13.35); the weight of P13.16's first text for `next` fails on an empty range
that `split` still splits (P13.41); `Array.qsort` has no lemmas (P13.33, PR-18); the three loops of `push`, `intersect` and `difference` reduce to list loops
with `ForInStep.done`, so no loop needs a port change (P13.36 to P13.38).

### P13.1 `[x]` Fix `hash2pow` in the packed Rabin-Karp (test first)
- Depends on: nothing.
- The bug (PROGRESS.md session 158): `RabinKarp.new` in
  `Leangrep/AhoCorasick/Packed/RabinKarp.lean` has
  `let hash2pow := (1 : UInt64) <<< (hashLen - 1).toUInt64`. Lean reduces a `UInt64` shift count
  modulo 64. Rust (`reference/aho-corasick-1.1.4/src/packed/rabinkarp.rs:65-68`) starts from 1
  and does `wrapping_shl(1)` `hash_len - 1` times, which is 0 from a hash length of 65. With a
  wrong `hash2pow` the rolling hash is wrong after the first window, so `findAt` finds a needle
  only where the search starts: needle sets whose shortest needle has 65 bytes or more miss
  matches (rg prints the lines, leangrep prints nothing and exits 1).
- Do, in this order:
  1. **The Lean test, and see it fail.** In `Tests/AutomataPrefilter.lean`, `rabinKarp` (the
     12,000 fixed-seed cases against `naiveFind`) only makes short needles. Add a second loop
     there, "long windows": for each `L` in `[1, 2, 3, 8, 31, 32, 33, 63, 64, 65, 66, 71, 100]`,
     300 times: a haystack of 400 bytes over the two letters `a` and `b` (from `Tests.Rng`);
     three needles: `hay.extract p1 (p1 + L + x)` with `p1 < 300` and `x < 5`, a random decoy of
     `L + 2` bytes, and `hay.extract p2 (p2 + L)` with `p2 < 300`; compare `rk.findAt hay pos
     stop` with `naiveFind` for the six pairs `(0, 400)`, `(1, 400)`, `(p2, 400)`, `(0, p1 + L)`,
     `(7, 390)`, `(p1 + 1, 1000)`. One check per comparison: 1,800 for each `L`, 23,400 in all.
     Run `lake test -- automata-prefilter`: the checks for `L` of 65, 66, 71 and 100 must fail
     now (session 158's own generator saw about 1,220 of each 1,800 fail) and the others pass.
     Write the failing count in PROGRESS.md. If none fails, the test is wrong: fix the test.
  2. **The case file, and see it fail.** Create `testdata/diff/needles.sh` with exactly this
     text (run in session 158 from a scratch copy: 31 cases, 13 fail before the fix, on lines
     18, 19, 22, 23, 34, 35 and 36; 18 pass):
     ```bash
     # Phase 13 (P13.1): needle sets for the multi-needle prefilter (the packed Rabin-Karp and, from
     # P13.8, the skip scan). Long needles: from 65 bytes the hash window is longer than a UInt64 has
     # bits, where `hash2pow` was wrong until P13.1. Then needles that are prefixes of each other,
     # short hash windows, and matches at the first and last byte and across the 64 KiB buffer.
     scratch

     # Two needles of 71 bytes with different first bytes; at 64 bytes; and of 128 bytes (-F -f).
     A=a$(printf '0123456789%.0s' 1 2 3 4 5 6 7)
     B=b$(printf '9876543210%.0s' 1 2 3 4 5 6 7)
     file long.txt "first line with nothing
     xx $A tail
     plain
     $B
     zz${B}zz
     $A
     "
     for flags in -n -c -o --column; do
       t $flags -e "$A" -e "$B" long.txt
       t $flags -e "${A:0:65}" -e "${B:0:65}" long.txt
       t $flags -e "${A:0:64}" -e "${B:0:64}" long.txt
     done
     t -n -F -e "$A" -e "$B" long.txt
     t -n -i -e "$A" -e "$B" long.txt
     H1=$(printf '1f40fc92da241694%.0s' 1 2 3 4 5 6 7 8)
     H2=$(printf '5267768822ee624d%.0s' 1 2 3 4 5 6 7 8)
     file hashes.txt "$H1
     $H2
     "
     file sums.txt "first line
     sum $H1  file1
     nothing here
     $H2
     "
     t -n -F -f hashes.txt sums.txt
     t -c -F -f hashes.txt sums.txt
     t -o -F -f hashes.txt sums.txt

     # One needle a prefix of another, in both orders: leftmost-first takes the first that matches.
     file pre.txt "foobar foo
     barfoo foobarbaz
     "
     t -o -e foo -e foobar pre.txt
     t -o -e foobar -e foo pre.txt
     t -o --column -e foobar -e foo -e bar pre.txt
     t -c -e foo -e foobar pre.txt

     # Hash windows of 1, 2 and 3 bytes (the shortest needle), and -i literals.
     t -o -e f -e oba pre.txt
     t -o -e fo -e bar pre.txt
     t -o -e foo -e baz pre.txt
     t -n -i -e FOO -e BaZ pre.txt
     t -o -i -e fn -e fo -e fi pre.txt

     # A match at the first byte, at the last byte without a newline, and across the 64 KiB buffer.
     file edge.txt "needle1 middle needle2"
     t -o -e needle1 -e needle2 edge.txt
     t -o --column -e needle1 -e needle2 edge.txt
     { head -c 65530 /dev/zero | tr '\0' 'x'; printf 'needle1 and needle2\n'; printf 'tail\n'; } > "$dir/big.txt"
     t -n -o -e needle1 -e needle2 big.txt
     t -c -e needle1 -e needle2 big.txt
     t --column -o -e needle2 -e needle1 big.txt
     ```
     In the file no line is indented (the strings span lines: an indented copy would put the
     spaces into the test files). Run `scripts/difftest.sh testdata/diff/needles.sh`:
     `18 passed, 13 failed` before the fix.
  3. **The fix.** Replace the line by Rust's loop:
     ```lean
       -- Rust: `hash_2pow = 1`, then `wrapping_shl(1)` `hash_len - 1` times: 0 from 65 on. One
       -- shift by `hashLen - 1` is not the same: Lean takes a `UInt64` shift count modulo 64.
       let hash2pow := Nat.repeat (fun h : UInt64 => h <<< 1) (hashLen - 1) 1
     ```
     Change nothing else in the function (P13.3 proves a lemma about exactly this form).
     Session 158 checked the value by giving it to searchers `new` had built: `findAt` then
     agreed with the naive search on all 1,800 comparisons at each hash length, 65 to 100 included.
  4. Run the four commands. Then the documents: remove the "Known bug" sentence from the
     `packed/rabinkarp.rs` row of PORT_MAP.md; in PROGRESS.md "Performance notes" ("Several
     needles") say the bug is fixed; add `needles.sh` to TESTING.md's list of case files.
- Done when: `lake test -- automata-prefilter` passes with at least 23,400 more checks than
  before the task, and step 1's failure was seen and recorded; `scripts/difftest.sh` passes with
  `needles.sh` whole (31 cases more than before: 2,762 + 31); the four commands pass; the
  benchmark gate of rule 7 on `one_literal_casei`, `one_alternate`, `one_alternate_casei`,
  `tree_alternates` shows no case over 8% (the hash is computed once per regex, so nothing
  should move).

### P13.2 `[x]` The proof library: its build, its rules, and the rolling hash
- Depends on: P13.1.
- Creates the library and its first module, with the lemmas session 158 already proved.
  Nothing under `Leangrep/` changes, so the `leangrep` binary's sha256 is the same before and
  after (check it: `sha256sum .lake/build/bin/leangrep`).
- Do:
  1. `lakefile.lean`, after `lean_lib Tests`:
     ```lean
     -- Proofs about the port (PLAN.md Phase 13, DECISIONS.md D-020). Nothing imports it: `leangrep`
     -- and the tests are built without it. A default target, so that `lake build` checks the proofs.
     @[default_target] lean_lib LeangrepProofs
     ```
  2. `LeangrepProofs.lean`: a doc comment (what the library is, that nothing imports it, the rules
     of PLAN.md Phase 13) and `import LeangrepProofs.Basic`,
     `import LeangrepProofs.AhoCorasick.Packed.RabinKarp`. Every later proof module is added here.
  3. `LeangrepProofs/Basic.lean`, in `namespace Leangrep.Proofs`, exactly:
     ```lean
     /-- `i + 1` does not wrap below a bound. -/
     theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
       have hlt := USize.lt_iff_toNat_lt.mp hi
       have hsz := lim.toNat_lt_size
       rw [USize.toNat_add]
       have h1 : (1 : USize).toNat = 1 := by simp
       rw [h1]
       exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

     /-- A `uget` is the `get!` the specifications use. -/
     theorem uget_eq (hay : ByteArray) (i : USize) (h : i.toNat < hay.size) :
         hay.uget i h = hay[i.toNat]! := by
       simp [ByteArray.uget, getElem!_pos, h]
       rfl

     /-- `Nat.all` as a `∀` (core has `Nat.all_succ` only). -/
     theorem nat_all_eq_true {n : Nat} {f : (i : Nat) → i < n → Bool} :
         n.all f = true ↔ ∀ i (h : i < n), f i h = true := by
       induction n with
       | zero => simp
       | succ n ih =>
         rw [Nat.all_succ, Bool.and_eq_true, ih]
         constructor
         · rintro ⟨h1, h2⟩ i hi
           by_cases hin : i = n
           · subst hin; exact h2
           · exact h1 i (by omega)
         · intro h
           exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
     ```
  4. `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`: `import Leangrep.AhoCorasick.Packed.RabinKarp`
     and `import LeangrepProofs.Basic`; `namespace Leangrep.AhoCorasick.Packed`;
     `open RabinKarp Leangrep.Proofs`. First the specification, exactly:
     ```lean
     /-- `pat` occurs in `hay` at `pos` and ends by `stop`. -/
     def Occurs (pat hay : ByteArray) (pos stop : Nat) : Prop :=
       pos + pat.size ≤ stop ∧ ∀ j, j < pat.size → hay[pos + j]! = pat[j]!

     instance (pat hay : ByteArray) (pos stop : Nat) : Decidable (Occurs pat hay pos stop) := by
       unfold Occurs; exact inferInstance

     /-- `m` is the leftmost-first match of `pats` in `hay[pos:stop]`: the smallest start, then the
     smallest needle index, the needle ending by `stop`. -/
     structure IsLeftmostFirst (pats : Array ByteArray) (hay : ByteArray) (pos stop : Nat) (m : Match) :
         Prop where
       id_lt : m.id < pats.size
       start_ge : pos ≤ m.start
       stop_eq : m.stop = m.start + pats[m.id]!.size
       occurs : Occurs pats[m.id]! hay m.start stop
       leftmost : ∀ p id, pos ≤ p → p < m.start → id < pats.size → ¬ Occurs pats[id]! hay p stop
       first : ∀ id, id < m.id → ¬ Occurs pats[id]! hay m.start stop

     /-- No needle occurs in `hay[pos:stop]`. -/
     def NoOccurrence (pats : Array ByteArray) (hay : ByteArray) (pos stop : Nat) : Prop :=
       ∀ p id, pos ≤ p → id < pats.size → ¬ Occurs pats[id]! hay p stop

     /-- `2^n` in `UInt64`, wrapping: what Rust's loop of `wrapping_shl(1)` computes. -/
     def pow2 : Nat → UInt64
       | 0 => 1
       | n + 1 => pow2 n * 2

     /-- The hash `new` files a needle under: of its first `hashLen` bytes. -/
     def prefixKey (hashLen : Nat) (p : ByteArray) : UInt64 := hashRange p 0 hashLen
     /-- The hash `newSuffix` files a needle under: of its last `hashLen` bytes. -/
     def suffixKey (hashLen : Nat) (p : ByteArray) : UInt64 := hashRange p (p.size - hashLen) hashLen

     /-- What `new` (with `key := prefixKey rk.hashLen`) and `newSuffix` (with `suffixKey`) establish. -/
     structure WF (rk : RabinKarp) (pats : Array ByteArray) (key : ByteArray → UInt64) : Prop where
       patterns_eq : rk.patterns = pats
       size_pos : 0 < pats.size
       hashLen_pos : 0 < rk.hashLen
       hashLen_le : ∀ id, id < pats.size → rk.hashLen ≤ pats[id]!.size
       hash2pow_eq : rk.hash2pow = pow2 (rk.hashLen - 1)
       buckets_size : rk.buckets.size = numBuckets
       /-- Every needle is in the bucket of its key. -/
       mem_bucket : ∀ id, id < pats.size →
         (key pats[id]!, id) ∈ rk.buckets[bucketIndex (key pats[id]!)]!.toList
       /-- A bucket holds nothing else. -/
       bucket_sound : ∀ b h id, b < numBuckets → (h, id) ∈ rk.buckets[b]!.toList →
         id < pats.size ∧ h = key pats[id]! ∧ bucketIndex h = b
       /-- A bucket lists its needles in ID order. -/
       bucket_sorted : ∀ b, b < numBuckets → (rk.buckets[b]!.toList.map (·.2)).Pairwise (· < ·)
     ```
     Then the lemmas, exactly (they compile as printed; `repeat_shift_eq_pow2` is about the
     form P13.1 gave `hash2pow`):
     ```lean
     theorem go_step (hay : ByteArray) (pos len i : Nat) (h : UInt64) (hi : i < len) :
         hashRange.go hay pos len i h =
           hashRange.go hay pos len (i + 1) ((h <<< 1) + (hay[pos + i]!).toUInt64) := by
       rw [hashRange.go]; simp [hi]

     theorem go_done (hay : ByteArray) (pos len i : Nat) (h : UInt64) (hi : ¬ i < len) :
         hashRange.go hay pos len i h = h := by
       rw [hashRange.go]; simp [hi]

     theorem go_succ (hay : ByteArray) (pos n : Nat) : ∀ (k i : Nat) (h : UInt64), i + k = n →
         hashRange.go hay pos (n + 1) i h =
           hashRange.go hay pos n i h * 2 + (hay[pos + n]!).toUInt64 := by
       intro k
       induction k with
       | zero =>
         intro i h hik
         have : i = n := by omega
         subst this
         rw [go_step _ _ _ _ _ (by omega), go_done _ _ _ _ _ (by omega), go_done _ _ _ _ _ (by omega)]
         grind
       | succ k ih =>
         intro i h hik
         rw [go_step _ _ (n + 1) _ _ (by omega), go_step _ _ n _ _ (by omega)]
         exact ih (i + 1) _ (by omega)

     theorem hashRange_zero (hay : ByteArray) (pos : Nat) : hashRange hay pos 0 = 0 := by
       unfold hashRange; rw [go_done _ _ _ _ _ (by omega)]

     /-- Peel the last byte. -/
     theorem hashRange_succ (hay : ByteArray) (pos n : Nat) :
         hashRange hay pos (n + 1) = hashRange hay pos n * 2 + (hay[pos + n]!).toUInt64 := by
       unfold hashRange; exact go_succ hay pos n n 0 0 (by omega)

     /-- Peel the first byte. -/
     theorem hashRange_succ_left (hay : ByteArray) (pos : Nat) : ∀ n,
         hashRange hay pos (n + 1) = (hay[pos]!).toUInt64 * pow2 n + hashRange hay (pos + 1) n := by
       intro n
       induction n with
       | zero => rw [hashRange_succ, hashRange_zero, hashRange_zero]; simp [pow2]
       | succ n ih =>
         rw [hashRange_succ, ih, hashRange_succ hay (pos + 1) n]
         have : pos + 1 + n = pos + (n + 1) := by omega
         rw [this]; simp only [pow2]; grind

     /-- The rolling update is the hash of the next window, when `hash2pow = 2^(hashLen-1)`. -/
     theorem updateHash_hashRange (rk : RabinKarp) (hay : ByteArray) (pos : Nat)
         (hpos : 0 < rk.hashLen) (h2 : rk.hash2pow = pow2 (rk.hashLen - 1)) :
         rk.updateHash (hashRange hay pos rk.hashLen) hay[pos]! hay[pos + rk.hashLen]!
           = hashRange hay (pos + 1) rk.hashLen := by
       obtain ⟨n, hn⟩ : ∃ n, rk.hashLen = n + 1 := ⟨rk.hashLen - 1, by omega⟩
       unfold updateHash
       rw [h2, hn]
       simp only [Nat.add_sub_cancel]
       rw [hashRange_succ_left, hashRange_succ hay (pos + 1) n]
       have : pos + 1 + n = pos + (n + 1) := by omega
       rw [this]; grind

     /-- P13.1's `hash2pow` is `pow2`. -/
     theorem repeat_shift_eq_pow2 (n : Nat) : Nat.repeat (fun h : UInt64 => h <<< 1) n 1 = pow2 n := by
       induction n with
       | zero => rfl
       | succ n ih => simp only [Nat.repeat, ih, pow2]; grind

     theorem verify_iff (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
         rk.verify id hay pos stop = true ↔ Occurs rk.patterns[id]! hay pos stop := by
       unfold RabinKarp.verify Occurs
       simp [nat_all_eq_true]

     /-- The hash of a window depends only on its bytes. -/
     theorem hashRange_congr (a b : ByteArray) (pa pb len : Nat)
         (h : ∀ j, j < len → a[pa + j]! = b[pb + j]!) : hashRange a pa len = hashRange b pb len := by
       induction len with
       | zero => rw [hashRange_zero, hashRange_zero]
       | succ n ih => rw [hashRange_succ, hashRange_succ, ih (fun j hj => h j (by omega)), h n (by omega)]
     ```
     Put the axiom guard of rule 5 after `updateHash_hashRange`, `verify_iff` and
     `hashRange_congr`.
  5. `scripts/lint.sh`, two checks more (the function `check` takes a message, a pattern, a file
     filter and an optional pattern of lines to leave out):
     ```bash
     check "LeangrepProofs: no admit, axiom, native_decide, partial, opaque, unsafe or implemented_by" \
       '\b(admit|native_decide|implemented_by|unsafe)\b|^\s*(private |protected )?(axiom|partial|opaque)\b' \
       '^LeangrepProofs(/|\.lean)'
     check "LeangrepProofs may be imported only by LeangrepProofs" '^import LeangrepProofs' \
       '^(Leangrep|Tests|tools)(/|\.lean)|^Main\.lean'
     ```
     Show once that each works: add `theorem x : False := by admit` to a proof file and
     `import LeangrepProofs` to `Tests/Main.lean`, see `scripts/lint.sh` name both, remove them.
  6. Documents. CLAUDE.md: in "Build and test", `lake build` also "checks the proofs
     (`LeangrepProofs`)"; in "Layout", `LeangrepProofs.lean` and `LeangrepProofs/`; in "Code
     conventions", replace "**Allowed:** `partial def`. No proofs are required; do not spend
     sessions on termination proofs." by "**Allowed:** `partial def`, except for a definition a
     PLAN.md Phase 13 task makes total: that one stays total. Theorems about the port are written
     only in `LeangrepProofs`, by Phase 13 tasks, under that phase's rules; a port module holds
     only the termination proofs of its own definitions (and a `private` lemma they need)."; under "Also", add "A
     theorem of `LeangrepProofs` that stops compiling is a failing test: repair the proof or undo
     the change. Never delete or weaken a theorem." TESTING.md: a section "7. Proofs" (what
     `lake build` checks, the axiom guard, the two lint checks, that a proof is not a test of
     speed, and that each proved statement also has an executable check in a suite).
- Done when: `lake build` succeeds and builds `LeangrepProofs` (the job count rises; say by how
  much); the three guards are in the file and print only the three axioms; `scripts/lint.sh`
  prints `lint: ok` and step 5's two refusals were seen; the binary's sha256 is unchanged;
  `lake test` and `scripts/difftest.sh` as before the task.

### P13.3 `[x]` The invariant of a built searcher: `new_wf` and `newSuffix_wf`
- Depends on: P13.2.
- Proves that `RabinKarp.new` and `newSuffix` establish `WF` (the structure of P13.2): the
  needles kept, the hash length positive and at most every needle's length, `hash2pow` right,
  64 buckets, and each bucket holding exactly the needles of its key, in ID order.
- Run first (rule 3): add to `rabinKarp` in `Tests/AutomataPrefilter.lean` a check of the
  decidable fields of `WF` on built searchers: `patterns`, the two `hashLen` facts, 64 buckets,
  every needle `(key, id)` in bucket `bucketIndex key`, every bucket entry `(h, id)` with
  `id < size`, `h = key` and `bucketIndex h = b`, and each bucket's IDs strictly increasing; for
  `new` with the key `hashRange p 0 hashLen` and `newSuffix` with
  `hashRange p (p.size - hashLen) hashLen`. Inputs: every set of one or two needles of 1 to 3
  bytes over `a` and `b`, every fifth set of three, and one set of 200 needles of 2 to 4 bytes
  over three letters (it fills buckets). Session 158 ran this: 760 sets, 0 mismatches.
- Statements, in `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, exactly:
  ```lean
  /-- The bucket loop of `new` and `newSuffix` as a fold: what the `for` unfolds to. -/
  def bucketsOf (patterns : Array ByteArray) (key : ByteArray → UInt64) (n : Nat) :
      Array (Array (UInt64 × Nat)) :=
    (List.range' 0 n).foldl
      (fun buckets id => buckets.modify (bucketIndex (key patterns[id]!)) (·.push (key patterns[id]!, id)))
      (.replicate numBuckets #[])

  theorem bucketIndex_lt (h : UInt64) : bucketIndex h < numBuckets := by sorry

  /-- The invariant of the fold, by induction on `n` (`List.range'_concat`, `List.foldl_append`). -/
  theorem bucketsOf_spec (patterns : Array ByteArray) (key : ByteArray → UInt64) :
      ∀ n, n ≤ patterns.size →
        (bucketsOf patterns key n).size = numBuckets ∧
        (∀ id, id < n →
          (key patterns[id]!, id) ∈ (bucketsOf patterns key n)[bucketIndex (key patterns[id]!)]!.toList) ∧
        (∀ b h id, b < numBuckets → (h, id) ∈ (bucketsOf patterns key n)[b]!.toList →
          id < n ∧ h = key patterns[id]! ∧ bucketIndex h = b) ∧
        (∀ b, b < numBuckets → ((bucketsOf patterns key n)[b]!.toList.map (·.2)).Pairwise (· < ·)) := by
    sorry

  theorem new_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk) :
      WF rk pats (prefixKey rk.hashLen) := by sorry

  theorem newSuffix_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.newSuffix pats = some rk) :
      WF rk pats (suffixKey rk.hashLen) := by sorry
  ```
- How:
  1. `new_eq` and `newSuffix_eq`: what the two functions return, with each `for` loop as
     `bucketsOf`. Both proofs compiled in session 158 against copies of `new` and `newSuffix`
     with P13.1's fix in them (the copies had other names; the text below has the real ones):
     ```lean
     /-- What `new` returns: the loop is `bucketsOf`, and the guard held. -/
     theorem new_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk) :
         (!pats.isEmpty && pats.all fun x => !x.isEmpty) = true ∧
         rk = { patterns := pats,
                buckets := bucketsOf pats
                  (fun p => hashRange p 0 (pats.foldl (fun m p => min m p.size) pats[0]!.size)) pats.size,
                hashLen := pats.foldl (fun m p => min m p.size) pats[0]!.size,
                hash2pow := Nat.repeat (fun h : UInt64 => h <<< 1)
                  (pats.foldl (fun m p => min m p.size) pats[0]!.size - 1) 1 } := by
       simp only [RabinKarp.new, guard, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
         List.forIn_pure_yield_eq_foldl, bind_pure_comp] at h
       split at h
       · next hg =>
         simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_some,
           Option.some.injEq, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at h
         exact ⟨hg, by rw [← h]; rfl⟩
       · simp [failure, Alternative.failure] at h

     /-- What `newSuffix` returns: `new`'s searcher with the buckets keyed by each needle's last bytes. -/
     theorem newSuffix_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.newSuffix pats = some rk) :
         ∃ rk0, RabinKarp.new pats = some rk0 ∧
           rk = { rk0 with
             buckets := (bucketsOf pats (fun p => hashRange p (p.size - rk0.hashLen) rk0.hashLen) pats.size) } := by
       simp only [RabinKarp.newSuffix, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
         List.forIn_pure_yield_eq_foldl, bind_pure_comp] at h
       cases h0 : RabinKarp.new pats with
       | none => simp [h0] at h
       | some rk0 =>
         simp only [h0, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_some,
           Option.some.injEq, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at h
         exact ⟨rk0, rfl, by rw [← h]; rfl⟩
     ```
     `new_eq` also returns the guard (`(!pats.isEmpty && pats.all fun x => !x.isEmpty) = true`):
     it gives `size_pos` and that no needle is empty. The functions passed to `bucketsOf` are
     `prefixKey` and `suffixKey` of the hash length, unfolded.
  2. `bucketIndex_lt`: `bucketIndex h = (h % 64).toNat`; `UInt64.toNat_mod` and `Nat.mod_lt`.
  3. `bucketsOf_spec` by induction on `n`: `bucketsOf` at `n + 1` is one `modify` of `bucketsOf`
     at `n` (`List.range'_concat`, `List.foldl_append`). `modify` changes one bucket by a `push`
     (`Array.getElem_modify`, `Array.size_modify`, `Array.toList_push`). The pushed ID is `n`,
     larger than every ID already there, which keeps a bucket sorted (`List.pairwise_append`).
  4. The hash length: it is `pats.foldl (fun m p => min m p.size) pats[0]!.size`. Prove it is at
     most every needle's size (a lemma about `Array.foldl` and `min`, by induction on the list)
     and positive (every needle is non-empty, by the guard).
  5. `hash2pow_eq` from `repeat_shift_eq_pow2`. Assemble the two theorems.
- Done when: `new_wf` and `newSuffix_wf` are proved as printed, each with its axiom guard; the
  check of the fields is in `automata-prefilter` and passes (at least 760 checks more); `lake
  build` and `scripts/lint.sh` pass; nothing under `Leangrep/` changed (the binary's sha256 is
  the same as after P13.2).

### P13.4 `[x]` `findAt` and `matchAt` return the leftmost-first occurrence
- Depends on: P13.3.
- The main theorem of the first project: for every needle set `new` accepts, every haystack and
  every bounds, `findAt` returns `some m` exactly when `m` is the leftmost-first occurrence
  (`IsLeftmostFirst`: the smallest start at or after `pos`, then the smallest needle index, the
  needle ending by `min stop hay.size`), and `none` exactly when no needle occurs. Callers:
  `Prefilter.Choice.find` and `«prefix»` (`.rabinKarp`), so `Meta.Pre.search` (which needs the
  exact span), the PikeVM's and the lazy DFA's prefilter (which read only `span.start`), and
  grep-regex's inner-literal regex.
- Run first (rule 3): the executable form of the statement is `naiveFind` in
  `Tests/AutomataPrefilter.lean`, which `rabinKarp` already compares with `findAt` and `matchAt`
  (12,000 cases, and P13.1's long windows). Add the exhaustive part session 158 ran: every set
  of one or two needles of 1 to 3 bytes over `a` and `b` and every seventh set of three (602
  sets), every haystack over `a` and `b` of 0 to 6 bytes (127), every `pos` and `stop` in 0..8:
  `findAt` and `matchAt` against the naive search (12,385,548 comparisons, 0 mismatches; one
  check per needle set is enough).
- The port change (rule 7): `findFrom` in `Leangrep/AhoCorasick/Packed/RabinKarp.lean` becomes
  total, same body:
  ```lean
  def findFrom (self : RabinKarp) (hay : @& ByteArray) (stop pos : Nat) (hash : UInt64) :
      Option Match :=
    match self.checkBucket hash hay pos stop with
    | some m => some m
    | none =>
      if pos + self.hashLen ≥ stop then none
      else findFrom self hay stop (pos + 1) (self.updateHash hash hay[pos]! hay[pos + self.hashLen]!)
  termination_by stop - pos
  decreasing_by omega
  ```
  (with the doc comment it has, and `@&` kept). Benchmark gate: `one_literal_casei`,
  `one_alternate`, `one_alternate_casei`, `tree_alternates`, `tree_literal_casei`,
  `tree_alternates_casei`.
- Statements, exactly:
  ```lean
  /-- With the window's true hash, the bucket check finds the first needle (by ID) at `pos`. -/
  theorem checkBucket_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
      (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat)
      (hstop : pos + rk.hashLen ≤ stop) (hsz : stop ≤ hay.size) (m : Match) :
      rk.checkBucket (hashRange hay pos rk.hashLen) hay pos stop = some m ↔
        (m.start = pos ∧ m.id < pats.size ∧ m.stop = pos + pats[m.id]!.size ∧
          Occurs pats[m.id]! hay pos stop ∧ ∀ id, id < m.id → ¬ Occurs pats[id]! hay pos stop) := by
    sorry

  /-- The scan, by induction on `stop - pos`, with the invariant that `hash` is the window's hash. -/
  theorem findFrom_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
      (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (stop : Nat) (hsz : stop ≤ hay.size)
      (m : Match) : ∀ (n pos : Nat), stop - pos = n → pos + rk.hashLen ≤ stop →
        (rk.findFrom hay stop pos (hashRange hay pos rk.hashLen) = some m ↔
          IsLeftmostFirst pats hay pos stop m) := by
    sorry

  theorem findAt_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
      (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) (m : Match) :
      rk.findAt hay pos stop = some m ↔ IsLeftmostFirst pats hay pos (min stop hay.size) m := by sorry

  theorem findAt_eq_none_iff (rk : RabinKarp) (pats : Array ByteArray)
      (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) :
      rk.findAt hay pos stop = none ↔ NoOccurrence pats hay pos (min stop hay.size) := by sorry

  theorem matchAt_eq_some_iff (rk : RabinKarp) (pats : Array ByteArray)
      (wf : WF rk pats (prefixKey rk.hashLen)) (hay : ByteArray) (pos stop : Nat) (m : Match) :
      rk.matchAt hay pos stop = some m ↔
        (m.start = pos ∧ IsLeftmostFirst pats hay pos (min stop hay.size) m) := by sorry

  /-- End to end, with no invariant in the hypotheses: what a caller of `new` gets. -/
  theorem findAt_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (hay : ByteArray) (pos stop : Nat) (m : Match) :
      rk.findAt hay pos stop = some m ↔ IsLeftmostFirst pats hay pos (min stop hay.size) m :=
    findAt_eq_some_iff rk pats (new_wf pats rk h) hay pos stop m

  theorem findAt_none_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (hay : ByteArray) (pos stop : Nat) :
      rk.findAt hay pos stop = none ↔ NoOccurrence pats hay pos (min stop hay.size) :=
    findAt_eq_none_iff rk pats (new_wf pats rk h) hay pos stop

  theorem matchAt_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (hay : ByteArray) (pos stop : Nat) (m : Match) :
      rk.matchAt hay pos stop = some m ↔
        (m.start = pos ∧ IsLeftmostFirst pats hay pos (min stop hay.size) m) :=
    matchAt_eq_some_iff rk pats (new_wf pats rk h) hay pos stop m
  ```
- How:
  1. A lemma about `checkBucket.go bucket i` (induction on `bucket.size - i`, the pattern of the
     introduction): it returns the first entry at index `i` or later whose hash is `hash` and
     whose needle `verify`s, as `some ⟨id, pos, pos + size⟩`, and `none` when there is none.
  2. `checkBucket_eq_some_iff`. Left to right: the entry found is in the bucket, so its needle
     is real (`bucket_sound`), `verify_iff` gives `Occurs`, and a needle with a smaller ID that
     occurred at `pos` would have the window's hash (`hashRange_congr`: an occurrence makes the
     first `hashLen` bytes equal, and `hashLen_le`), so would be in the same bucket
     (`mem_bucket`), earlier in it (`bucket_sorted`), and would have been returned. Right to
     left: the same facts the other way.
  3. `findFrom_eq_some_iff` by induction on `stop - pos`. The invariant is that the hash passed
     is `hashRange hay pos rk.hashLen`; `updateHash_hashRange` (with `wf.hash2pow_eq` and
     `wf.hashLen_pos`) keeps it for `pos + 1`. A needle that occurs at `p` has
     `p + hashLen ≤ stop`, so the scan visits every `p` where one can occur. The companion for
     `none` is the same induction.
  4. `findAt` and `matchAt` unfold to one `if` and a call (`unfold RabinKarp.findAt`); the
     `min stop hay.size` is the `stop` of the lemmas.
- Done when: the three `_iff` theorems and the three corollaries (`findAt_spec`,
  `findAt_none_spec`, `matchAt_spec`, which have no `WF` hypothesis) are proved as printed, the
  corollaries with axiom guards; the exhaustive check is in `automata-prefilter` (at least 602
  checks more); the four commands pass; the benchmark gate of rule 7 holds.

### P13.5 `[x]` `prefixIds` and `suffixIds` return every needle at one end
- Depends on: P13.3 (P13.4's lemma about `checkBucket.go` is a model, not a dependency).
- What globset's prefix and suffix strategies use (`Globset.Strategy.prefix`, `.suffix`,
  P12.10b): all needles that are a prefix (a suffix) of a path, in ID order.
- Run first: session 158 compared both with the right-hand sides below on 760 needle sets and
  every haystack over `a` and `b` up to 7 bytes: 389,120 comparisons, 0 mismatches. Add that
  to `automata-prefilter` (one check per needle set).
- The port change (rule 7): remove `private` from `idsWhere` (a proof must name it). No gate
  (nothing compiled changes): show the binary's sha256 is unchanged instead.
- Statements, exactly:
  ```lean
  theorem prefixIds_spec (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (hay : ByteArray) :
      rk.prefixIds hay =
        ((List.range pats.size).filter fun id => decide (Occurs pats[id]! hay 0 hay.size)).toArray := by
    sorry

  theorem suffixIds_spec (pats : Array ByteArray) (rk : RabinKarp)
      (h : RabinKarp.newSuffix pats = some rk) (hay : ByteArray) :
      rk.suffixIds hay =
        ((List.range pats.size).filter fun id =>
          decide (pats[id]!.size ≤ hay.size ∧
            Occurs pats[id]! hay (hay.size - pats[id]!.size) hay.size)).toArray := by
    sorry
  ```
- How: `idsWhere` is a `foldl` over one bucket that keeps the IDs whose hash matches and that
  pass a test. Show it is `(bucket.toList.filter ...).map (·.2)` as an array. With `WF`: the
  bucket of the path's key holds every needle with that key (`mem_bucket`), only real needles
  (`bucket_sound`), in ID order (`bucket_sorted`); a needle that is a prefix of the path has the
  path's window hash (`hashRange_congr`), and `verify_iff` is the test. Two lists that are both
  strictly increasing and have the same members are equal: prove that once and use it twice.
- Done when: `prefixIds_spec` and `suffixIds_spec` are proved as printed, with axiom guards; the
  check is in `automata-prefilter`; `lake build`, `lake test`, `scripts/lint.sh` pass.

### P13.6 `[x]` The skip scan: definitions and tests (not used yet)
- Depends on: P13.2 (it amends CLAUDE.md, which until then allows no lemma in a port module).
  No theorem about the scan here; P13.7 proves it, P13.8 switches it on.
- A faster multi-needle scan that is not Rust's (Rust has Teddy, which is SIMD and out of
  scope; A-24 accepts the deviation). Idea: pick one byte offset `k` below the hash length;
  a position whose byte at offset `k` is not the byte any needle has there starts no needle,
  so skip it with a tight loop over a 256-entry table; at a position that passes, look for the
  first needle. Two ways to look, both measured: by the window's hash and its bucket
  (`checkBucket`, good for short windows), or needle by needle among the needles that have that
  byte at offset `k` (good for long windows, where hashing a window per candidate costs more
  than the rolling scan). Measured in session 158 on `one.txt` (15.6 MB), the rolling scan
  against this code: 75.8 to 6.7 ms (`-i Utf8Sequences`), 78.1 to 8.1 (the 4-way alternation),
  96.5 to 26.6 (its `-i` form), 86.7 to 11.4 (`-i` of `fn`, `fo`, `fi`), 88.0 to 19.1 (`-i` of
  `the`, `and`), and 77.4 to 79.3 on two 60-byte needles of one common byte each (no gain, no
  loss). A first form that put the test and the candidate in one loop was twice slower (16 ms
  where this takes 6.7): keep the two loops as printed.
- Add to `Leangrep/AhoCorasick/Packed/RabinKarp.lean`, inside `namespace RabinKarp`, after
  `findAt` (and `import Leangrep.RegexSyntax.Rank` at the top), exactly:
  ```lean
  /-- `i + 1` does not wrap below a bound (for the termination proofs below). -/
  private theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
    have hlt := USize.lt_iff_toNat_lt.mp hi
    have hsz := lim.toNat_lt_size
    rw [USize.toNat_add]
    have h1 : (1 : USize).toNat = 1 := by simp
    rw [h1]
    exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

  /-- A skip table for a needle set: one byte offset `k` below the hash length, and the needles
  filed by their byte at `k`. A position whose byte at `k` is not in `set` starts no needle. -/
  structure Skip where
    /-- The offset whose byte is tested, below `hashLen`. -/
    k : Nat
    /-- `set[b] ≠ 0` iff some needle has byte `b` at offset `k`. -/
    set : ByteArray
    hs : set.size = 256
    /-- `groups[b]`: the needles with byte `b` at offset `k`, in ID order. -/
    groups : Array (Array Nat)
    /-- Verify a candidate by its window hash (short windows) and not needle by needle. -/
    byHash : Bool

  def offsetSet (patterns : Array ByteArray) (k : Nat) : ByteArray :=
    patterns.foldl (fun set p => set.set! p[k]!.toNat 1) (ByteArray.mk (.replicate 256 0))

  def offsetGroups (patterns : Array ByteArray) (k : Nat) : Array (Array Nat) :=
    (List.range patterns.size).foldl (fun g id => g.modify (patterns[id]![k]!).toNat (·.push id))
      (.replicate 256 #[])

  /-- How common the bytes at offset `k` are: the sum of their ranks (plus one each). Only a
  heuristic: every `k` below `hashLen` gives the same answers. -/
  def offsetCost (patterns : Array ByteArray) (k : Nat) : Nat :=
    let set := offsetSet patterns k
    (List.range 256).foldl
      (fun c b => if set[b]! != 0 then c + (RegexSyntax.Rank.BYTE_FREQUENCIES[b]!).toNat + 1 else c) 0

  /-- The skip table of a searcher, or `none` for more than 64 needles (the rolling scan stays). -/
  def Skip.new (rk : RabinKarp) : Option Skip :=
    if rk.patterns.size > 64 then none else
    let k := (List.range rk.hashLen).foldl
      (fun best k => if offsetCost rk.patterns k < offsetCost rk.patterns best then k else best) 0
    let set := offsetSet rk.patterns k
    if hs : set.size = 256 then
      some { k, set, hs, groups := offsetGroups rk.patterns k, byHash := rk.hashLen ≤ 8 }
    else none

  /-- The first `j` in `[i, lim)` whose byte is in `set`, or `lim`. -/
  def scanSet (set hay : @& ByteArray) (i lim : USize) (hs : set.size = 256)
      (h : lim.toNat ≤ hay.size) : USize :=
    if hi : i < lim then
      let b := hay.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) h)
      if set.uget b.toUSize (by rw [hs]; simpa using UInt8.toNat_lt b) != 0 then i
      else scanSet set hay (i + 1) lim hs h
    else lim
  termination_by lim.toNat - i.toNat
  decreasing_by
    have := toNat_succ_of_lt i lim hi
    have := USize.lt_iff_toNat_lt.mp hi
    omega

  /-- The first needle of `group` (IDs in order) that is a prefix of `hay[pos : stop]`. -/
  def checkGroup (self : RabinKarp) (group : @& Array Nat) (hay : @& ByteArray) (pos stop : Nat)
      (i : Nat) : Option Match :=
    if h : i < group.size then
      let id := group[i]
      if self.verify id hay pos stop then some ⟨id, pos, pos + self.patterns[id]!.size⟩
      else self.checkGroup group hay pos stop (i + 1)
    else none
  termination_by group.size - i

  /-- The first needle (by ID) at `pos` that ends by `stop`; `b` is the byte at `pos + s.k`. -/
  @[inline] def candidate (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (pos stop : Nat)
      (b : UInt8) : Option Match :=
    if s.byHash then self.checkBucket (hashRange hay pos self.hashLen) hay pos stop
    else self.checkGroup s.groups[b.toNat]! hay pos stop 0

  /-- The scan of `findAtSkip` from the byte index `i` (a position plus `s.k`). The test `i ≤ j`
  always holds (`scanSet` never goes back); it is there so that termination needs no lemma. -/
  def findSkipFrom (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (stop : Nat) (lim : USize)
      (h : lim.toNat ≤ hay.size) (i : USize) : Option Match :=
    let j := scanSet s.set hay i lim s.hs h
    if hj : i ≤ j ∧ j < lim then
      match self.candidate s hay (j.toNat - s.k) stop hay[j.toNat]! with
      | some m => some m
      | none => self.findSkipFrom s hay stop lim h (j + 1)
    else none
  termination_by lim.toNat - i.toNat
  decreasing_by
    -- the goal names the scan's result by its definition: restate it with `j`
    show lim.toNat - (j + 1).toNat < lim.toNat - i.toNat
    have := toNat_succ_of_lt j lim hj.2
    have := USize.le_iff_toNat_le.mp hj.1
    have := USize.lt_iff_toNat_lt.mp hj.2
    omega

  /-- `findAt` by the skip. A haystack of `USize.size` bytes or more cannot exist at run time; the
  test sends it to `findAt`, so that the two functions are equal with no hypothesis on the size. -/
  def findAtSkip (self : RabinKarp) (s : Skip) (hay : @& ByteArray) (pos stop : Nat) : Option Match :=
    if hay.size < USize.size then
      let stop := min stop hay.size
      if pos + self.hashLen > stop then none else
      let lim := (stop - self.hashLen + s.k + 1).toUSize
      if h : lim.toNat ≤ hay.size then self.findSkipFrom s hay stop lim h (pos + s.k).toUSize
      else self.findAt hay pos stop
    else self.findAt hay pos stop
  ```
  The first lemma is `private`: it serves the two termination proofs and must not clash with
  the proof library's own. Say in the module header that `Skip` and `findAtSkip` are not Rust's and why. Nothing calls
  them yet, so no behaviour changes and no benchmark gate applies; the four commands must pass.
- Tests, in `rabinKarp` of `Tests/AutomataPrefilter.lean`:
  - exhaustive: every set of one or two needles of 1 to 3 bytes over `a` and `b` and every fifth
    set of three (759 sets), every haystack of 0 to 7 bytes (255), every `pos` and `stop` in
    0..9: `findAtSkip` with `{ s with byHash := true }` and with `{ s with byHash := false }`
    against `findAt` (session 158: 38,709,000 comparisons, 0 mismatches). One check per set and way.
  - the 12,000 fixed-seed cases and P13.1's long windows: where `Skip.new rk` is `some s`,
    `findAtSkip rk s` equals `findAt` (this covers `byHash` false, from a hash length of 9).
  - `Skip.new` is `none` for 65 needles and `some` for 64.
  - the fields of `SkipWF` (P13.7 prints it) as a `Bool`, on every skip table the tests above
    build: `k < hashLen`; for each of the 256 bytes, `set[b] ≠ 0` exactly when some needle has
    `b` at offset `k`; 256 groups; every needle in the group of its byte at `k`; every group
    entry a real needle with that byte; each group strictly increasing (session 158: 759 small
    sets and the nine needle sets of the benchmark's patterns, 0 failures).
- Done when: the definitions are in the module as printed and total (no `partial`); the tests
  pass (at least 2,277 checks more); the four commands pass; the binary may change (new code is
  linked) but `scripts/bench.sh -n 3 one_literal_casei one_alternate` is `ok`.

### P13.7 `[x]` The skip scan equals `findAt`
- Depends on: P13.4, P13.6.
- Statements, exactly (`open RabinKarp` in force):
  ```lean
  /-- What `Skip.new` establishes. -/
  structure SkipWF (rk : RabinKarp) (pats : Array ByteArray) (s : Skip) : Prop where
    k_lt : s.k < rk.hashLen
    /-- The safe skip: a byte outside the set is at offset `k` of no needle. -/
    set_iff : ∀ b : UInt8, s.set[b.toNat]! ≠ 0 ↔ ∃ id, id < pats.size ∧ pats[id]![s.k]! = b
    groups_size : s.groups.size = 256
    mem_group : ∀ id, id < pats.size → id ∈ s.groups[(pats[id]![s.k]!).toNat]!.toList
    group_sound : ∀ b id, b < 256 → id ∈ s.groups[b]!.toList →
      id < pats.size ∧ (pats[id]![s.k]!).toNat = b
    group_sorted : ∀ b, b < 256 → s.groups[b]!.toList.Pairwise (· < ·)

  theorem Skip.new_wf (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (s : Skip) (hs : Skip.new rk = some s) : SkipWF rk pats s := by sorry

  /-- The safe skip bound: where a needle occurs, the byte at offset `k` is in the set. -/
  theorem set_of_occurs (pats : Array ByteArray) (rk : RabinKarp) (s : Skip) (wf : SkipWF rk pats s)
      (hk : ∀ id, id < pats.size → rk.hashLen ≤ pats[id]!.size)
      (hay : ByteArray) (p stop id : Nat) (hid : id < pats.size) (h : Occurs pats[id]! hay p stop) :
      s.set[(hay[p + s.k]!).toNat]! ≠ 0 := by sorry

  /-- The theorem that licenses the optimization: the skip scan is `findAt`. -/
  theorem findAtSkip_eq (pats : Array ByteArray) (rk : RabinKarp) (h : RabinKarp.new pats = some rk)
      (s : Skip) (hs : Skip.new rk = some s) (hay : ByteArray) (pos stop : Nat) :
      rk.findAtSkip s hay pos stop = rk.findAt hay pos stop := by sorry
  ```
- How:
  1. `Skip.new_wf`. `Skip.new` is an `if`, a `foldl` that picks `k` (it starts from 0 and only
     takes members of `List.range rk.hashLen`, and `hashLen > 0` by `new_wf`, so `k < hashLen`:
     a lemma about that `foldl` by induction on the list), and the two tables. `offsetSet` is a
     `foldl` of `set!` over the needles: `set[b] ≠ 0` exactly when some needle was folded in
     with `p[k] = b` (induction on the list; `ByteArray.set!` at the same and at another index).
     `offsetGroups` is a `foldl` of `modify`/`push` over `List.range`, the same shape as
     `bucketsOf_spec` of P13.3 with the byte at `k` in place of the bucket index.
  2. `scanSet`: the pattern of `findByteFrom_spec` (P13.9 prints it): the result `j` has
     `i ≤ j ≤ lim`, `j < lim → set[hay[j]] ≠ 0`, and no index in `[i, j)` is in the set.
  3. `checkGroup`: as `checkBucket.go` in P13.4: the first ID of the group that `verify`s.
  4. `candidate` at a position `p` with `p + hashLen ≤ stop`: in both branches it is `some m`
     exactly when `m` is the first needle (by ID) occurring at `p`. With `byHash` this is
     `checkBucket_eq_some_iff` of P13.4. Without, a needle occurring at `p` has the byte
     `hay[p + k]` at offset `k`, so it is in that byte's group (`mem_group`), and the group is
     in ID order (`group_sorted`).
  5. `findSkipFrom` by induction on `lim.toNat - i.toNat`: a position skipped by `scanSet`
     starts no needle (`set_of_occurs`), and at a candidate step 4 applies. The byte index `i`
     stands for the position `i - k`; `lim` is `stop - hashLen + k + 1`, one past the last
     position's byte.
  6. `findAtSkip_eq`: in the two fallback branches it is `findAt` by definition. In the main
     branch both sides are characterised by `IsLeftmostFirst` and `NoOccurrence` (P13.4's
     corollaries for `findAt`; steps 1 to 5 for the skip), so they are equal: case on the
     result. The test `hay.size < USize.size` is what makes `toUSize` exact there.
- Done when: `Skip.new_wf`, `set_of_occurs` and `findAtSkip_eq` are proved as printed, with
  axiom guards; `lake build`, `lake test`, `scripts/lint.sh` pass. Nothing under `Leangrep/`
  changes in this task. If it does not fit a session, split at step 3 (rule 7).

### P13.8 `[x]` Use the skip scan; the benchmark gate
- Depends on: P13.7 (the theorem comes first: the scan is switched on only once it is proved
  equal).
- Do:
  1. **Controls first.** Add two cases to `scripts/bench.sh` after `one_alternate_casei`
     and to TESTING.md section 6 (`grep_case` needs no entry: its default answers `n/a`):
     `bench one_needles_dense one -c -i -e fn -e fo -e fi` and
     `bench one_needles_long one -c -e "$(printf 'e%.0s' {1..60})" -e "$(printf ' %.0s' {1..60})"`.
     Copy the binary (rule 7) and measure the base on them and on the cases below.
  2. `Leangrep/RegexAutomata/Util/Prefilter.lean`: `Choice.rabinKarp` gets a second field,
     `(skip : Option AhoCorasick.Packed.RabinKarp.Skip)`; `rabinKarpNew` fills it with
     `RabinKarp.Skip.new rk`; `Choice.find` calls `rk.findAtSkip s` when it is `some s` and
     `rk.findAt` when `none`; `«prefix»` (`matchAt`) and `isFast` do not change (`isFast` stays
     false, so no strategy choice and no inner-literal decision changes). Fix the patterns that
     match `.rabinKarp _` (`grep -rn 'rabinKarp' Leangrep Tests tools`). Update the module
     header and the `ponytail:` note above `Choice.new`.
  3. The four commands. `automata-prefilter` compares every `Choice` with the PikeVM; it must
     pass unchanged.
  4. The benchmark gate (rule 7), all 47 cases, and a profile of `one_literal_casei`
     (`scripts/bench.sh -n 1 -P 30 one_literal_casei`): `RabinKarp.findFrom` should be gone from
     the top and `scanSet` in its place.
- Done when (the six limits are provisional, set from the kernel measured in session 158 with
  about a third of slack; a session that measures otherwise records why and proposes the
  number, as P12.11 did): `scripts/bench.sh -n 5`, `ok`, at most `one_literal_casei` 45 ms (98
  before), `one_alternate` 50 ms (105), `one_alternate_casei` 75 ms (127), `tree_literal_casei`
  90 ms (138), `tree_alternates` 80 ms (129), `tree_alternates_casei` 110 ms (153); no case,
  the two controls included, more than 8% slower than the base; the four commands pass; `lake
  build` still proves `findAtSkip_eq`; PROGRESS.md "Performance notes" ("Several needles") and
  DECISIONS.md D-013 say what `Choice.rabinKarp` runs now.

### P13.9 `[x]` `memchr` and its five siblings: total, and specified
- Depends on: P13.2.
- The six byte searches of `Leangrep/Memchr.lean` are under every line operation
  (`LineStep.next`, `Lines.locate`), binary detection, the one-byte prefilters and `memmem`'s
  rare-byte scan; `memchr` alone is 22 to 67% of the plain-literal cases' samples (session 158).
  This task proves each returns the first (the last) index in the clamped range whose byte
  matches. The theorems carry the hypothesis `hay.size < USize.size`: it is true of every array
  at run time and not provable in Lean (it is the `-- unreachable` branch of `findByte`).
- Run first (rule 3): in suite `memchr` (`Tests/Memchr.lean`), every haystack over `a`, `b`, `c`
  of 0 to 6 bytes (1,093), every `start` and `stop` in 0..8: `memchr`, `memchr2`, `memchr3`
  against the first index, `memrchr`, `memrchr2`, `memrchr3` against the last index, of
  `[start, min stop size)` with a matching byte (use needles `a`; `a`, `b`; `a`, `b`, `d`).
  Session 158: 531,198 comparisons, 0 mismatches.
- The port changes (rule 7), in `Leangrep/Memchr.lean`: `clamp`, `findByteFrom`,
  `rfindByteFrom`, `findByte` and `rfindByte` become `protected` instead of `private`, and the
  two loops total, same bodies. `protected`, not public: `Bstr/ByteSlice.lean` opens
  `Leangrep.Memchr` and has a `findByte` and a `rfindByte` of its own, and a protected name is
  not brought in by `open`. A protected name must be written with its namespace, so qualify the
  14 uses in the file: `Memchr.clamp` (6 places), `Memchr.findByteFrom`, `Memchr.rfindByteFrom`,
  `Memchr.findByte` (3), `Memchr.rfindByte` (3). The whole module compiled this way in session
  158. The two loops:
  ```lean
  @[specialize] protected def findByteFrom (p : UInt8 → Bool) (hay : @& ByteArray)
      (i stop : USize) (h : stop.toNat ≤ hay.size) : USize :=
    if hi : i < stop then
      if p (hay.uget i (Nat.lt_of_lt_of_le ((USize.lt_iff_toNat_lt).mp hi) h)) then i
      else Memchr.findByteFrom p hay (i + 1) stop h
    else stop
  termination_by stop.toNat - i.toNat
  decreasing_by
    have hlt := USize.lt_iff_toNat_lt.mp hi
    have hs := stop.toNat_lt_size
    have : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add]
      have h1 : (1 : USize).toNat = 1 := by simp
      rw [h1]
      exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
    omega
  @[specialize] protected def rfindByteFrom (p : UInt8 → Bool) (hay : @& ByteArray)
      (start stop none : USize) (h : stop.toNat ≤ hay.size) : USize :=
    if hi : start < stop then
      let i := stop - 1
      have hi' : i.toNat < hay.size := by
        have a := USize.lt_iff_toNat_lt.mp hi
        have h1 : (1 : USize) ≤ stop := USize.le_iff_toNat_le.mpr (by simp; omega)
        rw [USize.toNat_sub_of_le _ _ h1]
        simp
        omega
      if p (hay.uget i hi') then i
      else Memchr.rfindByteFrom p hay start i none (Nat.le_of_lt hi')
    else none
  termination_by stop.toNat
  decreasing_by
    have a := USize.lt_iff_toNat_lt.mp hi
    have h1 : (1 : USize) ≤ stop := USize.le_iff_toNat_le.mpr (by simp; omega)
    show (stop - 1).toNat < stop.toNat
    rw [USize.toNat_sub_of_le _ _ h1]
    simp
    omega
  ```
  (keep their doc comments; `toNat_succ_of_lt`'s proof text is inlined above because `Leangrep`
  cannot import the proof library). In the proof library the helpers are `Memchr.findByteFrom`
  and so on. Benchmark gate: `one_miss`, `one_literal`,
  `one_literal_word`, `one_dense`, `one_invert`, `one_every_line`, `tree_literal`, `tree_files`.
  These loops are the hottest in the port: if a case moves more than 8%, compare the generated C
  of the two versions (`.lake/build/ir/Leangrep/Memchr.c`) before anything else.
- Statements, in `LeangrepProofs/Memchr.lean` (`namespace Leangrep.Memchr`,
  `open Leangrep.Proofs`), exactly:
  ```lean
  /-- `i` is the first index of `[start, stop)` whose byte satisfies `p`. -/
  def IsFirst (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
    start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, start ≤ j → j < i → p hay[j]! = false

  /-- `i` is the last index of `[start, stop)` whose byte satisfies `p`. -/
  def IsLast (p : UInt8 → Bool) (hay : ByteArray) (start stop i : Nat) : Prop :=
    start ≤ i ∧ i < stop ∧ p hay[i]! = true ∧ ∀ j, i < j → j < stop → p hay[j]! = false

  theorem memchr_eq_some_iff (b : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memchr b hay start stop = some i ↔ IsFirst (· == b) hay start (min stop hay.size) i := by sorry

  theorem memchr_eq_none_iff (b : UInt8) (hay : ByteArray) (start stop : Nat)
      (hsz : hay.size < USize.size) :
      memchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b := by sorry

  theorem memchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memchr2 b1 b2 hay start stop = some i ↔
        IsFirst (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by sorry

  theorem memchr3_eq_some_iff (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memchr3 b1 b2 b3 hay start stop = some i ↔
        IsFirst (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i := by sorry

  theorem memrchr_eq_some_iff (b : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memrchr b hay start stop = some i ↔ IsLast (· == b) hay start (min stop hay.size) i := by sorry

  theorem memrchr_eq_none_iff (b : UInt8) (hay : ByteArray) (start stop : Nat)
      (hsz : hay.size < USize.size) :
      memrchr b hay start stop = none ↔ ∀ j, start ≤ j → j < min stop hay.size → hay[j]! ≠ b := by sorry

  theorem memrchr2_eq_some_iff (b1 b2 : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memrchr2 b1 b2 hay start stop = some i ↔
        IsLast (fun x => x == b1 || x == b2) hay start (min stop hay.size) i := by sorry

  theorem memrchr3_eq_some_iff (b1 b2 b3 : UInt8) (hay : ByteArray) (start stop i : Nat)
      (hsz : hay.size < USize.size) :
      memrchr3 b1 b2 b3 hay start stop = some i ↔
        IsLast (fun x => x == b1 || x == b2 || x == b3) hay start (min stop hay.size) i := by sorry
  ```
- How:
  1. The forward loop. This proof compiled in session 158 against the module changed as above:
     ```lean
     /-- The loop returns the first index in `[i, stop)` whose byte satisfies `p`, or `stop`. -/
     theorem findByteFrom_spec (p : UInt8 → Bool) (hay : ByteArray) (stop : USize) (h : stop.toNat ≤ hay.size) :
         ∀ (n : Nat) (i : USize), stop.toNat - i.toNat = n → i.toNat ≤ stop.toNat →
           let r := Memchr.findByteFrom p hay i stop h
           i.toNat ≤ r.toNat ∧ r.toNat ≤ stop.toNat ∧ (r.toNat < stop.toNat → p hay[r.toNat]! = true) ∧
             ∀ j, i.toNat ≤ j → j < r.toNat → p hay[j]! = false := by
       intro n
       induction n with
       | zero =>
         intro i hn hle
         have hi : ¬ i < stop := by rw [USize.lt_iff_toNat_lt]; omega
         rw [Memchr.findByteFrom]; simp only [hi, dite_false]
         refine ⟨hle, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun j h1 h2 => by omega⟩
       | succ n ih =>
         intro i hn hle
         have hi : i < stop := by rw [USize.lt_iff_toNat_lt]; omega
         have hlt := USize.lt_iff_toNat_lt.mp hi
         rw [Memchr.findByteFrom]; simp only [hi, dite_true]
         have hs := toNat_succ_of_lt i stop hi
         have hu := uget_eq hay i (Nat.lt_of_lt_of_le hlt h)
         split
         · next hp =>
           refine ⟨Nat.le_refl _, hle, fun _ => by rw [← hu]; exact hp, fun j h1 h2 => by omega⟩
         · next hp =>
           obtain ⟨a, b, c, d⟩ := ih (i + 1) (by omega) (by omega)
           refine ⟨by omega, b, c, fun j h1 h2 => ?_⟩
           by_cases hj : j = i.toNat
           · subst hj; rw [← hu]; simpa using hp
           · exact d j (by omega) h2
     ```
  2. The reverse loop, the same way, by induction on `stop.toNat`: the result `r` of
     `rfindByteFrom p hay start stop none h` is either `none` with no matching index in
     `[start, stop)`, or an index in `[start, stop)` whose byte matches with none after it.
     State it with the original `stop` passed as `none`, as `rfindByte` calls it.
  3. `findByte` and `rfindByte`: `clamp` gives `stop' = min stop hay.size` and
     `start' = min start stop'`; under `hsz`, `stop'.toUSize.toNat = stop'` and the same for
     `start'` (`by simp [Nat.toUSize, Nat.mod_eq_of_lt ...]`), so the `if h :` holds and the
     loop's result converts back. An empty range (`start ≥ stop'`) gives `none` on both sides.
  4. The eight theorems: each function is `findByte` or `rfindByte` with its predicate.
- Done when: the eight theorems are proved as printed, with axiom guards; the exhaustive check
  is in suite `memchr` (at least 1,093 checks more); the two loops are total and the five
  helpers public; the four commands pass; the benchmark gate holds.

### P13.10 `[x]` Lines: `LineStep.next` and `Lines.locate`
- Depends on: P13.9.
- `LineStep.next` is the loop of every line-by-line path of `Searcher/Core.lean`
  (`for line in stepper.matches buf`), and `Lines.locate` turns the offset the matcher returns
  into the line the fast path reports (`findByLineFast`). The theorems say the lines are lines:
  not empty, no terminator inside, ending with a terminator or at the end.
- Run first (rule 3): in suite `searcher-lines` (`Tests/SearcherLines.lean`), every haystack
  over the terminator and one other byte of 0 to 8 bytes (511): `locate` for every offset in
  the buffer, `next` for every `pos` and `end` in the buffer, against the right-hand sides below
  as `Bool`s. Session 158: 37,886 comparisons with `count`'s (P13.11), 0 mismatches.
- Statements, in `LeangrepProofs/Searcher/Lines.lean` (`namespace Leangrep.Searcher`,
  `open Leangrep.Matcher`), the first three declarations of this block exactly (`count_eq` is
  P13.11's):
  ```lean
  /-- `[s, e)` is a line of `bytes[.. stop]` for the terminator `t`: not empty, no terminator before
  its last byte, and it ends with a terminator or at `stop`. -/
  def IsLine (t : UInt8) (bytes : ByteArray) (stop s e : Nat) : Prop :=
    s < e ∧ e ≤ stop ∧ (∀ j, s ≤ j → j + 1 < e → bytes[j]! ≠ t) ∧ (bytes[e - 1]! = t ∨ e = stop)

  theorem LineStep.next_spec (st : LineStep) (bytes : ByteArray) (h : st.end ≤ bytes.size)
      (hsz : bytes.size < USize.size) :
      (st.next bytes = none ↔ st.end ≤ st.pos) ∧
      (∀ s e st', st.next bytes = some ((s, e), st') →
        s = st.pos ∧ IsLine st.lineTerm bytes st.end s e ∧ st' = { st with pos := e }) := by sorry

  /-- `locate` on the zero-width range the fast path passes: the line that holds offset `i`. -/
  theorem locate_zero_spec (bytes : ByteArray) (t : UInt8) (i : Nat) (hi : i < bytes.size)
      (hsz : bytes.size < USize.size) :
      let l := Lines.locate bytes t (Match.zero i)
      l.start ≤ i ∧ i < l.end ∧ IsLine t bytes bytes.size l.start l.end ∧
        (l.start = 0 ∨ bytes[l.start - 1]! = t) := by sorry

  /-- For P13.11, where `count` becomes `countRange`: a `USize` loop, exact below `USize.size`. -/
  theorem count_eq (bytes : ByteArray) (t : UInt8) (hsz : bytes.size < USize.size) :
      Lines.count bytes t = ((List.range bytes.size).filter fun i => bytes[i]! == t).length := by sorry
  ```
- How: unfold `LineStep.next` and case on `memchr`'s result with `memchr_eq_some_iff` and
  `memchr_eq_none_iff` (P13.9). For `locate` with `Match.zero i`: the start is one past the last
  terminator before `i` (`memrchr_eq_some_iff` on `[0, i)`), or 0; the `if` on
  `bytes[range.end - 1]!` is false or leads to the same end, because a terminator at `i - 1`
  makes the start `i`; the end is one past the first terminator at or after `i`, or the size.
- No port change, so no benchmark gate.
- Done when: `LineStep.next_spec` and `locate_zero_spec` are proved as printed, with axiom
  guards; the check is in `searcher-lines`; `lake build`, `lake test`, `scripts/lint.sh` pass.

### P13.11 `[x]` Counting lines without the copy: `Lines.countRange`
- Depends on: P13.10.
- `Core.countLines` (`Searcher/Core.lean`) counts the terminators of `buf[lastLineCounted : upto]`
  as `Lines.count (buf.extract ..) ..`: a copy, then `ByteArray.foldl` with a closure per byte.
  `Lines.count` is 16 to 28% of the plain-literal cases with `-n` (session 158). Measured on
  `one.txt` in 200-byte pieces: 8.3 ms for the copy and count, 4.7 ms for the loop below (4.2
  against 5.0 on the whole file). A small gain; the task is here because the loop also gives
  `count` a definition a proof can unfold (`ByteArray.foldl` has no lemmas in core).
- Add to `Leangrep/Searcher/Lines.lean`, in `namespace Lines`, before `count`:
  ```lean
  /-- `acc` plus the number of bytes equal to `t` in `bytes[i : stop]`. -/
  def countFrom (t : UInt8) (bytes : @& ByteArray) (i stop : USize) (h : stop.toNat ≤ bytes.size)
      (acc : USize) : USize :=
    if hi : i < stop then
      let b := bytes.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hi) h)
      countFrom t bytes (i + 1) stop h (if b == t then acc + 1 else acc)
    else acc
  termination_by stop.toNat - i.toNat
  decreasing_by
    have := toNat_succ_of_lt i stop hi
    have := USize.lt_iff_toNat_lt.mp hi
    omega

  /-- The number of bytes equal to `t` in `bytes[start : stop]` (bounds clamped), without a copy. -/
  def countRange (bytes : ByteArray) (t : UInt8) (start : Nat := 0) (stop : Nat := bytes.size) : Nat :=
    let stop := min stop bytes.size
    let start := min start stop
    if h : stop.toUSize.toNat ≤ bytes.size then
      (countFrom t bytes start.toUSize stop.toUSize h 0).toNat
    else 0 -- unreachable: a `ByteArray`'s size fits in a `USize`
  ```
  (`toNat_succ_of_lt` of the proof library is not visible in `Leangrep`: put a `private theorem
  toNat_succ_of_lt` above `countFrom`, with the text P13.6 prints for `RabinKarp.lean`.) Then define
  `count bytes lineTerm := countRange bytes lineTerm`, and in `Core.countLines` replace
  `Lines.count (buf.extract c.lastLineCounted upto) c.config.lineTerm.asByte` by
  `Lines.countRange buf c.config.lineTerm.asByte c.lastLineCounted upto`. Search for other
  callers that count an `extract` (`grep -rn 'Lines.count' Leangrep`) and treat them the same.
- Run first: in `searcher-lines`, `countRange` against the right-hand side of `countRange_eq`
  for every haystack of 0 to 8 bytes over the terminator and one other byte and every `start`
  and `stop` in 0..10 (session 158: 61,831 comparisons, 0 mismatches); and `count` against
  `count_eq`.
- Statements, in `LeangrepProofs/Searcher/Lines.lean`: `count_eq` as P13.10 prints it, and
  ```lean
  theorem countRange_eq (bytes : ByteArray) (t : UInt8) (start stop : Nat) (hsz : bytes.size < USize.size) :
      Lines.countRange bytes t start stop =
        ((List.range (min stop bytes.size - start)).filter fun d => bytes[start + d]! == t).length
  ```
  How: `countFrom` by induction on `stop.toNat - i.toNat` (the `USize` pattern): its result is
  `acc` plus the number of matching indices in `[i, stop)`, and does not wrap because that number
  is at most `stop.toNat < USize.size`. `count_eq` is `countRange_eq` at `0` and `bytes.size`.
- Benchmark gate (rule 7): `one_literal_word`, `one_dense`, `one_surrounding_words`,
  `one_invert`, `out_invert_8m`, `tree_literal`, `tree_word`.
- Done when: `countRange_eq` and `count_eq` are proved as printed, with axiom guards; the checks
  are in `searcher-lines`; the four commands pass; the gate holds, and PROGRESS.md records the
  change in the cases above (the expected gain is small: say what was measured).

### P13.12 `[x]` `memchr` through libc (Q-21 answered yes: A-26)
- Depends on: P13.9. The user answered Q-21 in session 195 (DECISIONS.md A-26): "yes you may use SIMD for
  Memchr.memchr and its five siblings. Lets try to not break any theorems though". Part 1's "SIMD is out of
  scope" is amended for these six functions. This task does the two libc covers (`memchr`, `memrchr`); P13.12b,
  directly below, is the four others. The user's condition is a line of the "done when" below: no theorem of
  `LeangrepProofs` changes, which `@[extern]` with the Lean body kept as the definition allows (the kernel and every
  proof see only the body; only the compiled code calls C).
- `@[extern]` implementations of `Memchr.memchr` and `Memchr.memrchr` (the FFI
  policy of part 1: in `Leangrep/Memchr.lean` only, each keeping its Lean definition as its
  body; the C goes in `c/` beside `leangrep_os.c`, built by `lakefile.lean` the same way).
  The Lean body is then the specification P13.9 proved, and the one new assumption is that the
  C function returns what the body returns: test it differentially in suite `memchr` (the
  exhaustive check of P13.9 runs the compiled function; add haystacks of 0 to 300 bytes with
  every alignment of `start`, so that libc's word and vector paths are reached). `memchr2`,
  `memchr3` and their reverses have no libc counterpart: leave them.
- Done when (written in session 195, with the user's condition of A-26): the suite passes, with the new
  differential check (the compiled `Memchr.memchr` and `Memchr.memrchr`, which now run the C, against `Memchr.findByte`
  and `Memchr.rfindByte` with `(· == n1)`, the Lean body, on haystacks of 0 to 300 bytes and every alignment of
  `start`, and `stop` inside, at and beyond the size); the four commands pass; `scripts/bench.sh -n 5` has `one_miss`
  at most 12 ms (18 today, of which `memchr` is 9; provisional) and no case over 8% slower (rule 7's gate: copy the
  binary first, both runs in PROGRESS.md); `scripts/lint.sh` still allows `@[extern]` only where CLAUDE.md says;
  TESTING.md and CLAUDE.md name the new C file; **and, the user's condition, every theorem of `LeangrepProofs`
  compiles unchanged: `lake build` succeeds, `git diff --stat LeangrepProofs LeangrepProofs.lean` is empty (no proof,
  no statement and no axiom guard edited, P13.9's eight theorems and every later theorem that names these functions
  included), and the diff of `Leangrep/Memchr.lean` shows no change to the body of either definition, only the added
  attribute, borrowing marks (`@&`) on parameters, and comments.** If a proof stops compiling because a function became `@[extern]`, do not edit the proof:
  undo the change, write what failed in PROGRESS.md, and put a proposal in DECISIONS.md part 3.
- Done in session 196 (one session, no split; PROGRESS.md has the numbers). `c/leangrep_memchr.c` (`leangrep_memchr`, `leangrep_memrchr`: libc's
  `memchr` and `memrchr` behind `Memchr.clamp`'s clamping, array and both `Nat`s borrowed, a `Nat` that is not a scalar larger than any array),
  built by a second `target` and `extern_lib` in `lakefile.lean`; `@[extern]` and `@&` on `Memchr.memchr` and `Memchr.memrchr`, bodies unchanged;
  suite `memchr`'s `libcDifferential` (9,275,616 comparisons, 0 mismatches). No theorem of `LeangrepProofs` changed (`git diff --stat` empty).
  `one_miss` 19 to 10 ms (best of five).

### P13.12b `[x]` SIMD for `memchr2`, `memchr3`, `memrchr2` and `memrchr3`: measure first, drop if no case gains
- **Dropped, no case gains** (session 197; PROGRESS.md has the numbers in full). Step 1: nothing the binary runs reaches
  `Accel.findRev` (`memrchr2` and `memrchr3` are not in the binary: `nm` has no such symbol); step 2: none of the 47 cases of
  `scripts/bench.sh` calls `memchr2` or `memchr3` even once (gdb breakpoint counts: 0 hits in every case; the profile has 0 samples
  in either, against the 10% threshold), so no case can gain. No C was written; nothing under `Leangrep/`, `c/`, `lakefile.lean`,
  `LeangrepProofs/` or `Tests/` changed.
- Depends on: P13.12 (this task extends the C file P13.12 adds, its `@[extern]` conventions, its differential check in suite
  `memchr` and its gate; read P13.12's PROGRESS.md entry first). Written in session 195 from the user's answer to Q-21
  (DECISIONS.md A-26: SIMD is allowed for the six functions, and no theorem may break). **The user's permission is not a
  requirement**: libc has no `memchr2`, `memchr3`, `memrchr2` or `memrchr3`, so any gain here is hand-written C, which this task
  writes only if a measurement says it pays. No C is printed below on purpose: nothing of it has been compiled or timed.
- What the four are (read from the tree in session 195; check each with `grep -rnE "memr?chr[23]\b" Leangrep --include='*.lean'`
  before relying on it): `Leangrep/Memchr.lean` defines them over `Memchr.findByte` and `Memchr.rfindByte` (the same
  `USize` loops as `memchr`, with a predicate for two or three bytes). Callers: `memchr2` and `memchr3` in `Choice.find`
  (`Leangrep/RegexAutomata/Util/Prefilter.lean`, the prefilter of the `meta` `Pre` strategy, the PikeVM and the lazy DFA, chosen
  by `memchr2New` and `memchr3New` when the needles are two or three single bytes) and in `Dfa/Accel.lean` (`findFwd`);
  `memrchr2` and `memrchr3` only in `Dfa/Accel.lean` (`findRev`), whose callers are in `Dfa/Search.lean`.
- Steps, in order. Do not skip to step 4.
  1. **Which production paths reach them.** Find out, by `grep` for the importers of `Dfa/Search.lean` and `Dfa/Accel.lean`,
     whether anything the `leangrep` binary runs (`Leangrep/Core`, `RegexAutomata/Meta`) reaches `Accel.findFwd` or
     `Accel.findRev`. If not, `memrchr2` and `memrchr3` are reached by tests only and are out of this task (say so in PROGRESS.md);
     `memchr2` and `memchr3` stay in through `Choice.find`.
  2. **Which benchmark cases reach them.** List the cases of `scripts/bench.sh` whose pattern gives a prefilter of two or three
     single bytes (alternations such as `a|b`, `-e x -e y`, classes such as `[ab]` followed by a literal). Profile each
     (`scripts/bench.sh -p CASE`; TESTING.md section 6 says how to read the output) and write into PROGRESS.md a table: case, the
     share of samples in the four functions (name the frame the profile shows). If no case spends at least 10% of its samples in
     them, stop here: go to "Dropped".
  3. **A prototype outside the repository** (a scratch directory: compile the C with the same `cc` flags as `lakefile.lean` and link it with a small
     Lean program or a C driver against the repository's built objects; do not edit `Leangrep/`). Time the Lean loops (`Memchr.memchr2` and `Memchr.memchr3` as they are)
     against a C function with SSE2 (and AVX2) on: a 15.6 MB haystack with no match (the size of `one_miss`), a 15.6 MB haystack
     with the match in the last 100 bytes, and haystacks of 64 B, 1 KB and 64 KB at several `start` alignments. Best of five runs
     each. Rust's approach, which the prototype follows, is in `reference/memchr-2.8.3/src/arch/generic/memchr.rs` (the `Two`
     and `Three` types: one compare per needle, the masks or-ed, a move-mask, then the lowest set bit for a forward search
     and the highest for a reverse one; one unaligned load at the start, then an aligned loop of four vectors, then a final
     unaligned load that overlaps the last; a haystack shorter than one vector is searched byte by byte) and
     `reference/memchr-2.8.3/src/arch/x86_64/sse2/memchr.rs` and `avx2/memchr.rs` (SSE2 is the baseline of x86_64; AVX2 is chosen
     once, at run time, when the CPU has it). No load may touch a byte outside `[start, stop)` of the clamped range: a vector
     load that would is replaced by the overlapping load or by the byte loop. Write the prototype's numbers into PROGRESS.md.
     **Go on only if the C is at least 2 times faster than the Lean loop on the 15.6 MB miss**; otherwise go to "Dropped".
  4. **The code.** Only now write the C, in the file P13.12 added and with its conventions (borrowed `ByteArray`, a `Nat` that is
     not a scalar read as larger than any array, `Option Nat` built as P13.12 builds it), and the `@[extern]` attribute on each
     of the functions the measurements justified (their Lean bodies unchanged). Architectures (Linux only, D-014): x86_64 gets
     SSE2 and, if step 3 shows AVX2 pays, AVX2 behind a run-time test (a function with `__attribute__((target("avx2")))` and
     `__builtin_cpu_supports`); aarch64 gets NEON only if an aarch64 machine is at hand to test it (code that has not been
     run is not shipped); every other target, and aarch64 without that test, gets a portable C loop selected by `#if`. A Lean
     fallback is **not** possible: an `@[extern]` function's compiled callers never run its Lean body, so the portable path is
     C too. Mark each deliberate shortcut `-- ponytail: <its limit>, <the upgrade path>` (CLAUDE.md rule 6).
  5. **The differential test** (suite `memchr`, with P13.12's): the compiled function against `Memchr.findByte` or
     `Memchr.rfindByte` with the same predicate, for haystacks of 0 to 300 bytes over a small alphabet, every alignment of
     `start` (0 to 63), `stop` inside, at and beyond the size and below `start`, needles that are equal to each other, and
     bytes 0, 127, 128 and 255 as needles and as haystack bytes (a signed-compare mistake shows only there). Add the 15.6 MB
     cases of step 3 (a miss and a hit near the end) for the compiled function, so that the aligned loop runs.
  6. **The gate** (rule 7): copy the binary before editing; after the four commands, `scripts/bench.sh -n 5 -t 300` for
     the cases of step 2 and `one_miss one_literal_word tree_literal start_literal`, base then new. No case may be more than
     8% slower. A case **gains** when three paired batches (rule 7's method) show its median of bests at least 5% faster.
- **The user's condition (A-26), as in P13.12**: no theorem of `LeangrepProofs` changes. `git diff --stat LeangrepProofs
  LeangrepProofs.lean` is empty and the bodies of the four definitions are unchanged. If a proof stops compiling, undo, write what
  failed in PROGRESS.md and put a proposal in DECISIONS.md part 3; never edit the proof.
- Done when, one of two:
  - **Shipped**: steps 1 to 6 are in PROGRESS.md with their numbers (the profile table, the prototype's timings, both gate runs);
    at least one case of step 2 gains (step 6); the differential check passes with its counts printed; the four commands pass;
    `scripts/lint.sh` prints `lint: ok`; the user's condition holds (`git diff --stat LeangrepProofs LeangrepProofs.lean` empty,
    `lake build` succeeds); TESTING.md and CLAUDE.md say which architectures get which code. A function whose step 3 or step 6
    numbers did not justify it keeps its plain Lean definition and is named as such in PROGRESS.md.
  - **Dropped**: step 2's table or step 3's timings show no case can gain (no case spends 10% of its samples in the four functions,
    or the C is under 2 times faster, or, after step 4, step 6 shows no case 5% faster: then undo step 4's changes with `git checkout`
    before marking). The task is then marked `[x]` with the line "dropped, no case gains" and the numbers that decided it,
    PROGRESS.md has them in full, and nothing under `Leangrep/`, `c/`,
    `LeangrepProofs/` or `Tests/` has changed (a prototype stays outside the repository).

### P13.17 `[x]` Glob tokens: a semantics, its runnable form, the literal strategy
- Depends on: P13.2.
- PR-15's first milestone (DECISIONS.md A-25). A glob is parsed into tokens (`Token`,
  `Leangrep/Globset/Glob.lean`) and matched by a regex built from them; nothing says what the
  tokens mean. This task writes it down twice: as a program, `matchesB`, which suite `glob` runs
  against Rust's recorded answers and against the regexes, and as an inductive, `Matches`, which
  the proofs use. `matchesB_iff` ties the two. Then the first strategy: a glob that `Glob.literal`
  calls a literal matches exactly that path.
- The semantics is over **bytes**: the regex is `(?-u)`, so `?` is one byte, a class bound that
  is not ASCII counts byte by byte, and case folding is ASCII. `*` and `?` do not match `/`
  under `literalSeparator` (every glob the port builds has it: `GitignoreBuilder.addLine`,
  `TypesBuilder.build`); a class does. Byte 47 is `/`.
- Session 159 ran this text: 0 of 113,560 comparisons with `glob.jsonl` differ, 0 of 2,004,288
  with the regexes. **What the proofs do not cover**: that the regex built by `tokensToRegex`,
  run by the regex engine, decides `Matches`. That link stays tested (this task's suite check,
  and `scripts/difftest.sh` against rg), not proved.
- Port change (rule 7): remove `private` from `literalString` in `Leangrep/Globset/Glob.lean`.
  Gate: `walk_ignore_rules walk_ignore_strategies tree_files`.
- Do:
  1. **The block in the suite, and see it pass (rule 3).** In `Tests/Glob.lean`, directly after
     the line `open Leangrep.Globset`, paste exactly, the two marker lines included:
     ```lean
     -- BEGIN matchesB (PLAN.md P13.17: the same text in LeangrepProofs/Globset/Glob.lean and Tests/Glob.lean)
     /-- ASCII case folding, as `(?i)` does in a `(?-u)` regex. -/
     def foldByte (ci : Bool) (b : UInt8) : UInt8 := if ci && 65 ≤ b && b ≤ 90 then b + 32 else b

     /-- The byte members of a class, as the `(?-u)` regex reads the escaped text: a bound that is not
     ASCII contributes its UTF-8 bytes one by one, and a range runs from the last byte of its start to
     the first byte of its end. -/
     def classItems (ranges : Array (Char × Char)) : List (UInt8 × UInt8) :=
       ranges.toList.flatMap fun (s, e) =>
         let bs := String.utf8EncodeChar s
         if s == e then bs.map fun b => (b, b)
         else
           let be := String.utf8EncodeChar e
           (bs.dropLast.map fun b => (b, b)) ++ [(bs.getLast!, be.head!)] ++ (be.tail.map fun b => (b, b))

     /-- Is the byte in the class? With `ci`, a letter is in if either of its cases is. -/
     def classHasB (ci negated : Bool) (ranges : Array (Char × Char)) (x : UInt8) : Bool :=
       let items := classItems ranges
       let inSet := fun (y : UInt8) => items.any fun it => it.1 ≤ y && y ≤ it.2
       let up := 65 ≤ x && x ≤ 90
       let lo := 97 ≤ x && x ≤ 122
       (inSet x || (ci && ((up && inSet (x + 32)) || (lo && inSet (x - 32))))) != negated

     /-- Do the tokens match exactly these bytes? One branch per token, every split tried. Token lists
     with an alternation are outside this program (it answers `false`). -/
     def matchesB (o : GlobOptions) : List Token → List UInt8 → Bool
       | [], w => w.isEmpty
       | .literal c :: ts, w =>
         let u := String.utf8EncodeChar c
         u.length ≤ w.length && (w.take u.length).map (foldByte o.caseInsensitive) == u.map (foldByte o.caseInsensitive) &&
           matchesB o ts (w.drop u.length)
       | .any :: ts, w => match w with
         | b :: r => !(o.literalSeparator && b == 47) && matchesB o ts r
         | [] => false
       | .zeroOrMore :: ts, w => (List.range (w.length + 1)).any fun k =>
           !(o.literalSeparator && (w.take k).contains 47) && matchesB o ts (w.drop k)
       | .recursivePrefix :: ts, w => (List.range (w.length + 1)).any fun k =>
           (k == 0 || (w.take k).getLast? == some 47) && matchesB o ts (w.drop k)
       | .recursiveSuffix :: ts, w => match w with
         | b :: rest => b == 47 && (List.range (rest.length + 1)).any fun k => matchesB o ts (rest.drop k)
         | [] => false
       | .recursiveZeroOrMore :: ts, w => match w with
         | b :: rest => b == 47 && (matchesB o ts rest ||
             (List.range rest.length).any fun k => rest[k]? == some 47 && matchesB o ts (rest.drop (k + 1)))
         | [] => false
       | .class negated ranges :: ts, w => match w with
         | b :: r => classHasB o.caseInsensitive negated ranges b && matchesB o ts r
         | [] => false
       | .alternates _ :: _, _ => false

     /-- The glob matches the path, as a program (the glob `**` alone matches everything). -/
     def globMatchesB (g : Glob) (p : ByteArray) : Bool :=
       g.tokens == #[.recursivePrefix] || matchesB g.opts g.tokens.toList p.data.toList
     -- END matchesB
     ```
     Before `def run`, add exactly:
     ```lean
     /-- P13.17: `matchesB`, the runnable form of the proof library's glob semantics (the block above
     is the same text as in `LeangrepProofs/Globset/Glob.lean`; `scripts/lint.sh` compares the two),
     against Rust globset's recorded answers, against each glob's regex on a grid of short paths,
     and against what each match strategy claims. Globs with an alternation are outside `matchesB`
     and are skipped. A path ending in `..` has no file name for globset, so Rust's basename and
     extension strategies may differ from the glob's regex there: those paths are counted apart. -/
     def semanticsTests : TestM Unit := do
       let noAlt (ts : Array Token) : Bool :=
         ts.all fun t => match t with
           | .alternates _ => false
           | _ => true
       -- (1) Rust's answers
       let records ← Golden.load "glob"
       let some header := records[0]? | fail "semantics" "glob.jsonl is empty"
       let .ok gpaths := header.getObjValAs? (Array String) "paths" | fail "semantics" "glob.jsonl has no paths"
       let mut golden := 0
       let mut goldenBad := 0
       for j in records.extract 1 records.size do
         let r : Except String (Glob × Array Char) := do
           let glob ← j.getObjValAs? String "glob"
           let opts ← goldenOpts (← j.getObjValAs? String "opts")
           let bits ← j.getObjValAs? String "matches"
           let g ← (GlobBuilder.build { glob, opts }).mapError toString
           return (g, bits.toList.toArray)
         let .ok (g, bits) := r | continue
         if !noAlt g.tokens then continue
         for h : i in [0:gpaths.size] do
           golden := golden + 1
           if globMatchesB g gpaths[i].toUTF8 != (bits[i]! == '1') then
             goldenBad := goldenBad + 1
             if goldenBad ≤ 3 then fail "semantics" s!"glob.jsonl: glob {repr g.glob} path {repr gpaths[i]}"
       check s!"semantics: {golden} comparisons with glob.jsonl, {goldenBad} wrong" (golden ≥ 100000 && goldenBad == 0)
       -- (2) the regex and (3) the strategies, on every glob of one to three pieces
       let pieces : Array String := #["a", "b", ".", "/", "*", "**", "?", "[ab]", "[!a]", "\\*", "é", "[a-é]"]
       let mut globTexts : Array String := #["**/*.a", "**/*.", "**/a/b", "**/.a", "**/a*", "**/*a", "**/a/*.[ab]",
         "**/a.b", "*.ab", "a/**/b", "a/**/*", "**/a/**", "**/..", "**/.*"]
       for x in pieces do
         globTexts := globTexts.push x
         for y in pieces do
           globTexts := globTexts.push (x ++ y)
           for z in pieces do globTexts := globTexts.push (x ++ y ++ z)
       -- every path over `a`, `b`, `.`, `/` of up to four bytes, and a few with other bytes
       let mut paths : Array ByteArray := #[ByteArray.empty]
       let mut layer : Array ByteArray := #[ByteArray.empty]
       for _ in [0:4] do
         let mut next := #[]
         for p in layer do
           for b in #[97, 98, 46, 47] do next := next.push (p.push b)
         paths := paths ++ next
         layer := next
       for s in ["é", "a/é", "A", "a/A", "*", "a\nb", "ab/..", "../a", "a/b/.."] do paths := paths.push s.toUTF8
       paths := paths.push ⟨#[0xFF]⟩ |>.push ⟨#[97, 47, 0xC3]⟩
       let isDotDot (p : ByteArray) : Bool :=
         p == "..".toUTF8 || (p.size ≥ 3 && p.extract (p.size - 3) p.size == "/..".toUTF8)
       let mut regexN := 0
       let mut regexBad := 0
       let mut stratN := 0
       let mut stratBad := 0
       let mut dotdotN := 0
       let mut dotdotBad := 0
       for opts in [({ literalSeparator := true, backslashEscape := true, allowUnclosedClass := true } : GlobOptions),
           {}, { literalSeparator := true, caseInsensitive := true }] do
         for t in globTexts do
           let .ok g := GlobBuilder.build { glob := t, opts } | continue
           if !noAlt g.tokens then continue
           let .ok re := newRegex g.re | continue
           let strat := MatchStrategy.new g
           for p in paths do
             let s := globMatchesB g p
             regexN := regexN + 1
             if s != re.isMatch (.new p) then
               regexBad := regexBad + 1
               if regexBad ≤ 3 then fail "semantics" s!"regex: glob {repr t} path {p.toList}: matchesB {s}"
             let c := Candidate.fromBytes p
             -- `literal`, `basenameLiteral`, `ext` and `requiredExt` hold from the extractor; `prefix`
             -- and `suffix` only from the strategy (an all-literal glob has both: PLAN.md P13.17)
             let claims : List (Option Bool) := [
               g.literal.map fun lit => s == (p == lit.toUTF8),
               g.basenameLiteral.map fun lit => s == (c.basename == lit.toUTF8),
               g.ext.map fun ext => s == (c.ext == ext.toUTF8),
               g.requiredExt.map fun ext => !s || c.ext == ext.toUTF8,
               match strat with
               | .prefix pre => some (s == Strategy.startsWith pre.toUTF8 p)
               | .suffix suf comp =>
                 some (s == (Strategy.endsWith suf.toUTF8 p || (comp && p == (suf.drop 1).toString.toUTF8)))
               | _ => none]
             for claim in claims do
               let some ok := claim | continue
               if isDotDot p then
                 dotdotN := dotdotN + 1
                 if !ok then dotdotBad := dotdotBad + 1
               else
                 stratN := stratN + 1
                 if !ok then
                   stratBad := stratBad + 1
                   if stratBad ≤ 3 then fail "semantics" s!"strategy: glob {repr t} path {p.toList}: matchesB {s}"
       check s!"semantics: {regexN} comparisons with the regexes, {regexBad} wrong" (regexN ≥ 1000000 && regexBad == 0)
       check s!"semantics: {stratN} strategy claims on paths with a file name, {stratBad} wrong"
         (stratN ≥ 100000 && stratBad == 0)
       IO.println s!"glob: semantics: {golden} golden, {regexN} regex, {stratN} strategy claims; on paths ending in `..`: {dotdotBad} of {dotdotN} claims differ (Rust's own gap)"
     ```
     Call `semanticsTests` in `run`, after `prefixSuffixTests`. `lake test -- glob` must pass
     and print
     ``glob: semantics: 113560 golden, 2004288 regex, 379432 strategy claims; on paths ending in `..`: 269 of 8824 claims differ (Rust's own gap)``.
     A different count, or a failure, is rule 2: stop and record it.
  2. **One text, checked.** `Tests` does not import the proof library (D-020), so the block is
     pasted twice and `scripts/lint.sh` compares the two copies. In `scripts/lint.sh`, directly
     before the line that starts with `stubs=`, add exactly:
     ```bash
     # The runnable glob semantics is one text in two places (PLAN.md P13.17): the proof library
     # proves things about it, suite `glob` runs it, and neither imports the other.
     block() { sed -n '/^-- BEGIN matchesB/,/^-- END matchesB/p' "$1" 2>/dev/null; }
     if [ -e LeangrepProofs/Globset/Glob.lean ]; then
       if [ -z "$(block Tests/Glob.lean)" ] || [ "$(block Tests/Glob.lean)" != "$(block LeangrepProofs/Globset/Glob.lean)" ]; then
         echo "lint: the matchesB block differs between Tests/Glob.lean and LeangrepProofs/Globset/Glob.lean"
         status=1
       fi
     fi
     ```
     After step 3, change one character inside the block of one file, see `scripts/lint.sh`
     print the `lint: the matchesB block differs` line, and undo the change.
  3. **`LeangrepProofs/Globset/Glob.lean`** (add its import to `LeangrepProofs.lean`):
     `import Leangrep.Globset`, `import LeangrepProofs.Basic`, a module doc comment,
     `namespace Leangrep.Globset`. First the same block as in step 1, the marker lines included.
     Then exactly:
     ```lean
     mutual
     /-- The token adds text to the regex (only an alternation can add none). -/
     inductive Contributes (o : GlobOptions) : Token → Prop
       | literal (c : Char) : Contributes o (.literal c)
       | any : Contributes o .any
       | zeroOrMore : Contributes o .zeroOrMore
       | recursivePrefix : Contributes o .recursivePrefix
       | recursiveSuffix : Contributes o .recursiveSuffix
       | recursiveZeroOrMore : Contributes o .recursiveZeroOrMore
       | cls (negated : Bool) (ranges : Array (Char × Char)) : Contributes o (.class negated ranges)
       | altsEmptyOk (alts : Array (Array Token)) : o.emptyAlternates = true → 0 < alts.size → Contributes o (.alternates alts)
       | alts (alts : Array (Array Token)) (b : Array Token) : b ∈ alts.toList → Kept o b → Contributes o (.alternates alts)
     /-- The branch of an alternation is kept (`tokens_to_regex` drops a branch whose regex is empty). -/
     inductive Kept (o : GlobOptions) : Array Token → Prop
       | emptyOk (b : Array Token) : o.emptyAlternates = true → Kept o b
       | tok (b : Array Token) (t : Token) : t ∈ b.toList → Contributes o t → Kept o b
     end

     /-- The tokens match exactly these bytes. Independent of the regex: read off glob(7) and
     globset's documentation, then run against Rust's recorded answers. -/
     inductive Matches (o : GlobOptions) : List Token → List UInt8 → Prop
       | nil : Matches o [] []
       | literal (c : Char) (w r : List UInt8) (ts : List Token) :
           w.map (foldByte o.caseInsensitive) = (String.utf8EncodeChar c).map (foldByte o.caseInsensitive) →
           Matches o ts r → Matches o (.literal c :: ts) (w ++ r)
       | any (b : UInt8) (r : List UInt8) (ts : List Token) :
           (o.literalSeparator = true → b ≠ 47) → Matches o ts r → Matches o (.any :: ts) (b :: r)
       | zeroOrMore (w r : List UInt8) (ts : List Token) :
           (o.literalSeparator = true → (47 : UInt8) ∉ w) → Matches o ts r → Matches o (.zeroOrMore :: ts) (w ++ r)
       /-- `**/` at the start: nothing, or anything that ends in `/`. -/
       | recursivePrefix (w r : List UInt8) (ts : List Token) :
           (w = [] ∨ w.getLast? = some 47) → Matches o ts r → Matches o (.recursivePrefix :: ts) (w ++ r)
       /-- `/**` at the end: `/`, then anything. -/
       | recursiveSuffix (w r : List UInt8) (ts : List Token) :
           Matches o ts r → Matches o (.recursiveSuffix :: ts) (47 :: w ++ r)
       /-- `/**/` in the middle: `/`, or `/` anything `/`. -/
       | recursiveZeroOrMoreOne (r : List UInt8) (ts : List Token) :
           Matches o ts r → Matches o (.recursiveZeroOrMore :: ts) (47 :: r)
       | recursiveZeroOrMore (w r : List UInt8) (ts : List Token) :
           Matches o ts r → Matches o (.recursiveZeroOrMore :: ts) (47 :: w ++ 47 :: r)
       | cls (negated : Bool) (ranges : Array (Char × Char)) (b : UInt8) (r : List UInt8) (ts : List Token) :
           classHasB o.caseInsensitive negated ranges b = true → Matches o ts r → Matches o (.class negated ranges :: ts) (b :: r)
       | alts (alts : Array (Array Token)) (b : Array Token) (w : List UInt8) (ts : List Token) :
           b ∈ alts.toList → Kept o b → Matches o (b.toList ++ ts) w → Matches o (.alternates alts :: ts) w
       | altsNone (alts : Array (Array Token)) (w : List UInt8) (ts : List Token) :
           (∀ b, b ∈ alts.toList → ¬ Kept o b) → Matches o ts w → Matches o (.alternates alts :: ts) w

     /-- The glob matches the path (the glob `**` alone matches everything). -/
     def GlobMatches (g : Glob) (p : ByteArray) : Prop :=
       g.tokens = #[.recursivePrefix] ∨ Matches g.opts g.tokens.toList p.data.toList

     /-- The bytes of a run of literal tokens; `none` if a token is not a literal. -/
     def litBytes : List Token → Option (List UInt8)
       | [] => some []
       | .literal c :: ts => (litBytes ts).map (String.utf8EncodeChar c ++ ·)
       | _ :: _ => none

     theorem matchesB_iff (o : GlobOptions) (ts : List Token) (h : ∀ t, t ∈ ts → ∀ alts, t ≠ .alternates alts)
         (w : List UInt8) : matchesB o ts w = true ↔ Matches o ts w := by sorry

     /-- A run of literals matches exactly its bytes (case-sensitive options). -/
     theorem matches_literals_iff (o : GlobOptions) (ho : o.caseInsensitive = false) (ts : List Token) (lit w : List UInt8)
         (h : litBytes ts = some lit) : Matches o ts w ↔ w = lit := by sorry

     theorem literal_spec (g : Glob) (lit : String) (h : g.literal = some lit) (p : ByteArray) :
         GlobMatches g p ↔ p = lit.toUTF8 := by sorry
     ```
  4. Prove the three theorems. Helper lemmas are free (rule 1). An order that works on paper:
     - one inversion lemma per token at the head of the list, by `constructor` and `cases` on the
       `Matches` hypothesis: `matches_nil_iff : Matches o [] w ↔ w = []`,
       `matches_literal_cons_iff`, `matches_any_cons_iff`, `matches_zeroOrMore_cons_iff`,
       `matches_recursivePrefix_cons_iff`, `matches_recursiveSuffix_cons_iff`,
       `matches_recursiveZeroOrMore_cons_iff`, `matches_class_cons_iff`, each of the form
       `Matches o (tok :: ts) w ↔ ∃ …, w = … ∧ … ∧ Matches o ts r`;
     - `matchesB_iff` by induction on `ts` (the hypothesis `h` rules out `.alternates`): unfold
       `matchesB` one step with `simp only [matchesB]`, rewrite the right side with the inversion
       lemma, and turn `List.any` over `List.range` into `∃ k, k ≤ w.length ∧ …` with
       `List.any_eq_true` and `List.mem_range`; the witness in one direction is `w.take k`,
       `w.drop k` (`List.take_append_drop`), in the other the length of the first part;
     - `matches_literals_iff` by induction on `ts`; with `o.caseInsensitive = false`,
       `foldByte false b = b` (`simp [foldByte]`), so `List.map` of it is the identity;
     - `literalString_eq : literalString ts = some s → litBytes ts.toList = some s.toUTF8.data.toList`.
       `literalString` is an `Array.foldlM` in `Option`: go through `Array.foldlM_toList` and
       induct on the list with the accumulator general. `String.toUTF8` is `String.toByteArray`
       by definition, `String.toByteArray_push` is in core, and `[c].utf8Encode.data.toList =
       String.utf8EncodeChar c` should fall to `simp [List.utf8Encode]`;
     - `literal_spec`: `Glob.literal` is three steps in `Option` (`guard`, `literalString`, the
       emptiness test); `g.tokens = #[.recursivePrefix]` is impossible there (`literalString`
       of it is `none`); finish with `matches_literals_iff` and `ByteArray.ext`.
     `ByteArray.toList` has no lemma to `data.toList` in core: the statements use
     `p.data.toList`, keep to it.
- Done when: the three theorems are in the module as printed, each with its guard (rule 5);
  `lake build` passes; `lake test -- glob` prints the line of step 1 and passes;
  `scripts/lint.sh` prints `lint: ok` and step 2's failure was seen; the gate's two runs are in
  PROGRESS.md.

### P13.18 Three extractors (not used yet) and the basename lemmas: split into P13.18a and P13.18b (session 172; DECISIONS.md PR-16)
- Depends on: P13.17.
- **Split in session 172 (rule 7; DECISIONS.md PR-16).** Proving found that `Token`'s derived `==` is
  `opaque` (a nested inductive), so `basenameTokens_spec`, `basePrefix_spec` and `baseSuffix_spec`
  cannot be proved while the guards compare tokens with `==`. **P13.18a `[x]`**: the port code, the
  tests, the gate and `component_necessary` (it has no `==`). **P13.18b `[ ]`**: the other three
  theorems, as printed, once PR-16 is answered (option A changes the guards of `basenameTokens` and of
  the three extractors from `x == some .recursivePrefix` to `x matches some Token.recursivePrefix`;
  gate `walk_ignore_rules walk_ignore_strategies tree_files`). P13.19 and P13.20 depend on P13.18b.
  **Session 195: the user answered yes, PR-16 option A (DECISIONS.md A-26).** P13.18b is unblocked.
  The "done when" lines are at the end of the entry.
- A-25 (Q-25): three ways to read a strategy off a glob's tokens that are not Rust's. This task
  adds the functions that recognise the three shapes, tests them, and proves what the shapes
  mean at the level of token lists. Nothing calls the functions yet (P13.20 does), so no search
  changes its answer. Under `literalSeparator`, where `*` cannot cross a `/`:
  - `**/lit*`: the text after the path's last `/` starts with `lit`;
  - `**/*lit`: it ends with `lit`;
  - `**/lit…`: `lit` starts one of the path's components (necessary only: P13.20 still runs the
    glob's regex on such a path).
- **A path ending in `..`.** Rust's basename and extension strategies read `Candidate.basename`,
  which is empty for such a path (`Pathutil.fileName` is `none`), and so differ from the glob's
  regex there. The new functions read `Pathutil.lastComponent`, which returns `..` as it is: they
  agree with the regex on every path (session 159: 0 of 11,096, 13,870 and 45,771 claims, such
  paths included). Do not replace `lastComponent` by `Candidate.basename`.
- Port changes (rule 7; gate `walk_ignore_rules walk_ignore_strategies tree_files`):
  1. `Leangrep/Globset/Pathutil.lean`, directly before the doc comment of `normalizePath`, exactly:
     ```lean
     /-- The index after the last `/` among the first `i` bytes of `bs`; 0 when there is none. -/
     def afterLastSlash (bs : ByteArray) : Nat → Nat
       | 0 => 0
       | i + 1 => if bs[i]! == '/'.toUInt8 then i + 1 else afterLastSlash bs i

     /-- Not in Rust (PLAN.md P13.18): the text after the path's last `/`: all of it when there is
     none, empty when the path ends in `/`. Unlike `fileName`, a last component `..` is returned as it
     is, so the basename prefix and suffix strategies agree with the glob's regex on such a path. -/
     def lastComponent (path : ByteArray) : ByteArray :=
       path.extract (afterLastSlash path path.size) path.size
     ```
     and a line in the module header's list of differences: `afterLastSlash` and `lastComponent`
     are not in `pathutil.rs` (PLAN.md P13.18).
  2. `Leangrep/Globset/Glob.lean`, directly before the doc comment of `MatchStrategy`, exactly:
     ```lean
     /-- Not Rust's (PLAN.md P13.18, DECISIONS.md A-25): `**/lit*` whose `*` cannot cross a `/`. The
     glob matches a path exactly when the text after the path's last `/` starts with `lit`. -/
     def Glob.basenamePrefix (g : Glob) : Option String := do
       let rest ← g.basenameTokens
       guard (rest.back? == some .zeroOrMore)
       let lit ← literalString rest.pop
       if lit.isEmpty then none else some lit

     /-- Not Rust's: `**/*lit` whose `*` cannot cross a `/`. The glob matches a path exactly when the
     text after the path's last `/` ends with `lit`. -/
     def Glob.basenameSuffix (g : Glob) : Option String := do
       let rest ← g.basenameTokens
       guard (rest[0]? == some .zeroOrMore)
       let lit ← literalString (rest.extract 1 rest.size)
       if lit.isEmpty then none else some lit

     /-- Not Rust's: `**/lit…`, the run of literals after the `**/`. A path that matches has `lit` at
     the start of one of its components; this is necessary, not sufficient. -/
     def Glob.componentLiteral (g : Glob) : Option String := do
       guard !g.opts.caseInsensitive
       guard (g.tokens[0]? == some .recursivePrefix)
       let run := (g.tokens.extract 1 g.tokens.size).takeWhile fun t =>
         match t with
         | .literal _ => true
         | _ => false
       let lit ← literalString run
       if lit.isEmpty then none else some lit
     ```
     and a line in the module header: the three are not in `glob.rs` (A-25, P13.18).
- Do:
  1. **Tests first.** In `Tests/Glob.lean`, before `def run`, add exactly:
     ```lean
     /-- P13.18: the three extractors that are not Rust's (`basenamePrefix`, `basenameSuffix`,
     `componentLiteral`) and `Pathutil.lastComponent`: examples, then each extractor's claim against
     `matchesB` on the grid of `semanticsTests`' paths, those ending in `..` included (unlike
     `fileName`, `lastComponent` gives a last component `..` as it is). -/
     def extractorTests : TestM Unit := do
       let slashlit : GlobOptions := { literalSeparator := true }
       ex "extract_basepre1" "**/foo*" Glob.basenamePrefix (some "foo") slashlit
       ex "extract_basepre2" "**/foo*" Glob.basenamePrefix none
       ex "extract_basepre3" "**/*" Glob.basenamePrefix none slashlit
       ex "extract_basepre4" "**/foo*bar" Glob.basenamePrefix none slashlit
       ex "extract_basepre5" "foo*" Glob.basenamePrefix none slashlit
       ex "extract_basepre6" "**/f?o*" Glob.basenamePrefix none slashlit
       ex "extract_basepre7" "**/.*" Glob.basenamePrefix (some ".") slashlit
       ex "extract_basesuf1" "**/*foo" Glob.basenameSuffix (some "foo") slashlit
       ex "extract_basesuf2" "**/*foo" Glob.basenameSuffix none
       ex "extract_basesuf3" "**/*.tar.gz" Glob.basenameSuffix (some ".tar.gz") slashlit
       ex "extract_basesuf4" "**/*foo*" Glob.basenameSuffix none slashlit
       ex "extract_basesuf5" "*foo" Glob.basenameSuffix none slashlit
       ex "extract_complit1" "**/foo/*.[ch]" Glob.componentLiteral (some "foo/") slashlit
       ex "extract_complit2" "**/foo*bar" Glob.componentLiteral (some "foo") slashlit
       ex "extract_complit3" "**/foo/*" Glob.componentLiteral (some "foo/")
       ex "extract_complit4" "**/*foo" Glob.componentLiteral none slashlit
       ex "extract_complit5" "foo/*" Glob.componentLiteral none slashlit
       ex "extract_complit6" "**/foo/*" Glob.componentLiteral none { caseInsensitive := true }
       let last (n path want : String) :=
         checkEq n (Pathutil.lastComponent path.toUTF8).toList want.toUTF8.toList
       last "last1" "foo" "foo"
       last "last2" "a/b/foo" "foo"
       last "last3" "a/b/" ""
       last "last4" "" ""
       last "last5" "/" ""
       last "last6" "a/.." ".."
       last "last7" ".." ".."
       last "last8" "/foo" "foo"
       -- the claims, on every glob of one to four pieces and every path of up to four bytes
       let pieces : Array String := #["**/", "a", "b", ".", "/", "*", "?", "[ab]"]
       let mut globTexts : Array String := #[]
       for w in pieces do
         for x in pieces do
           globTexts := globTexts.push (w ++ x)
           for y in pieces do
             globTexts := globTexts.push (w ++ x ++ y)
             for z in pieces do globTexts := globTexts.push (w ++ x ++ y ++ z)
       let mut paths : Array ByteArray := #[ByteArray.empty]
       let mut layer : Array ByteArray := #[ByteArray.empty]
       for _ in [0:4] do
         let mut next := #[]
         for p in layer do
           for b in #[97, 98, 46, 47] do next := next.push (p.push b)
         paths := paths ++ next
         layer := next
       for s in ["a/b/..", "ab/..", "b/a/b", "a/ab", "ba/b/a"] do paths := paths.push s.toUTF8
       let mut n : Array Nat := #[0, 0, 0]
       let mut bad := 0
       for opts in [({ literalSeparator := true, backslashEscape := true, allowUnclosedClass := true } : GlobOptions), {}] do
         for t in globTexts do
           let .ok g := GlobBuilder.build { glob := t, opts } | continue
           for p in paths do
             let s := globMatchesB g p
             let lastC := Pathutil.lastComponent p
             -- `lit` at the start of a component: at 0, or right after a `/`
             let atComponent (lit : ByteArray) : Bool :=
               (List.range (p.size + 1)).any fun st =>
                 (st == 0 || p[st - 1]! == 47) && Strategy.startsWith lit (p.extract st p.size)
             let claims : List (Option Bool) := [
               g.basenamePrefix.map fun lit => s == Strategy.startsWith lit.toUTF8 lastC,
               g.basenameSuffix.map fun lit => s == Strategy.endsWith lit.toUTF8 lastC,
               g.componentLiteral.map fun lit => !s || atComponent lit.toUTF8]
             for h : k in [0:claims.length] do
               let some ok := claims[k] | continue
               n := n.modify k (· + 1)
               if !ok then
                 bad := bad + 1
                 if bad ≤ 3 then fail "extractors" s!"claim {k}: glob {repr t} path {p.toList}: matchesB {s}"
       check s!"extractors: claims {n} (prefix, suffix, component), {bad} wrong"
         (n[0]! ≥ 5000 && n[1]! ≥ 5000 && n[2]! ≥ 50000 && bad == 0)
       IO.println s!"glob: extractors: {n} claims (basename prefix, basename suffix, component literal), {bad} wrong"
     ```
     Call `extractorTests` in `run`, after `semanticsTests`. `lake test -- glob` must pass and print
     `glob: extractors: #[5190, 5190, 224900] claims (basename prefix, basename suffix, component literal), 0 wrong`.
  2. In `LeangrepProofs/Globset/Glob.lean`, exactly:
     ```lean
     /-- A glob `**/rest` whose `rest` cannot cross a `/` matches a path exactly when `rest` matches
     what follows the path's last `/` (run: 0 of 31,901). The new strategies rest on this. -/
     theorem basenameTokens_spec (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest) (pre base : List UInt8)
         (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
         Matches g.opts g.tokens.toList (pre ++ base) ↔ Matches g.opts rest.toList base := by sorry

     /-- `**/lit*` under `literal_separator`: the text after the last `/` starts with `lit`. -/
     theorem basePrefix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
         (hz : rest.back? = some .zeroOrMore) (hl : litBytes rest.pop.toList = some lit)
         (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
         Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <+: base := by sorry

     /-- `**/*lit` under `literal_separator`: the text after the last `/` ends with `lit`. -/
     theorem baseSuffix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
         (hz : rest[0]? = some .zeroOrMore) (hl : litBytes (rest.extract 1 rest.size).toList = some lit)
         (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
         Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <:+ base := by sorry

     /-- `**/lit…` : a path that matches has `lit` at the start of a component (a filter: the glob's
     regex still confirms). `lit` is the run of literals after the `**/`. -/
     theorem component_necessary (g : Glob) (run more : List Token) (lit : List UInt8)
         (h : g.tokens.toList = .recursivePrefix :: run ++ more) (hl : litBytes run = some lit)
         (ho : g.opts.caseInsensitive = false) (w : List UInt8) (hm : Matches g.opts g.tokens.toList w) :
         ∃ pre post, w = pre ++ lit ++ post ∧ (pre = [] ∨ pre.getLast? = some 47) := by sorry
     ```
  3. Prove them. An order that works on paper:
     - `basenameTokens_tokens : g.basenameTokens = some rest → g.tokens.toList = .recursivePrefix :: rest.toList`
       and `basenameTokens_noSep`: every token of `rest` is a literal other than `/`, or `.any`
       or `.zeroOrMore` with `g.opts.literalSeparator = true`. `Glob.basenameTokens` is a `do`
       block in `Option` with a `for` whose body is `guard` or `none`: unfold `forIn` on
       `rest.toList` by induction (the pattern "a loop with an early `return`" of this phase's
       "Proof patterns", with `Option` in place of `Id`);
     - `no_sep_of_matches`: under `basenameTokens_noSep`, `Matches o rest.toList w → (47 : UInt8) ∉ w`,
       by induction on the derivation. A literal other than `/` has no byte 47 in its
       encoding: a character is `/` exactly when its encoding is `[47]`, and every byte of a
       longer encoding is at least 128 (unfold `String.utf8EncodeChar`, four cases, `omega`);
     - `split_unique : pre ++ base = w ++ r → 47 ∉ base → 47 ∉ r → (pre = [] ∨ pre.getLast? = some 47) →
       (w = [] ∨ w.getLast? = some 47) → w = pre ∧ r = base` (compare lengths; the longer first part
       would put a 47 into the other's second part);
     - `basenameTokens_spec` from `matches_recursivePrefix_cons_iff`, `no_sep_of_matches` and
       `split_unique`;
     - `basePrefix_spec`, `baseSuffix_spec` from it, `matches_literals_iff`,
       `matches_zeroOrMore_cons_iff` and `List.prefix_iff_eq_append`, `List.suffix_iff_eq_append`
       (`rest.toList` is `rest.pop.toList ++ [.zeroOrMore]`, or `.zeroOrMore :: (rest.extract 1 rest.size).toList`);
     - `component_necessary` from `matches_recursivePrefix_cons_iff` and a lemma that a run of
       literals at the head of a list consumes exactly its bytes
       (`Matches o (run ++ more) w ↔ ∃ r, w = lit ++ r ∧ Matches o more r`, by induction on `run`).
- Done when (the original line, kept whole by the two parts below): the four theorems are in the module
  as printed, each with its guard; `lake test -- glob` prints the line of step 1 and passes;
  `scripts/lint.sh` prints `lint: ok`; `scripts/difftest.sh` passes with the same count as before the
  task; the gate's two runs are in PROGRESS.md. The parts' own lines are under their headings below.

### P13.18a `[x]` The port code, the extractor tests and component_necessary
- Depends on: P13.17.
- Everything of P13.18 above except the three theorems that need the token list from `basenameTokens`.
- Done when (session 172): steps 1 and 2's port code and `extractorTests`; `component_necessary`
  as printed with its guard; `lake test -- glob` prints the line of step 1 and passes; `scripts/lint.sh`
  prints `lint: ok`; `scripts/difftest.sh` passes with the same count as before; the gate's two runs
  are in PROGRESS.md (session 172).

### P13.18b `[x]` basenameTokens_spec, basePrefix_spec and baseSuffix_spec (Q-26 answered yes, option A: A-26)
- Depends on: P13.18a. The user's answer to Q-26 (DECISIONS.md PR-16) came in session 195: yes, option A, so the guards of
  `Glob.basenameTokens` and of the three P13.18 extractors compare with `matches` (`x matches some Token.recursivePrefix`),
  not `==`; that port change is part of this task, with the gate below.
- Done when: `basenameTokens_spec`, `basePrefix_spec` and `baseSuffix_spec` in the module as
  printed, each with its guard, with the port change PR-16 accepts (if it is option A, with its own
  gate: the four commands, then `walk_ignore_rules walk_ignore_strategies tree_files`, base against
  new, no case over 8% slower, both runs in PROGRESS.md); `lake build`, `lake test -- glob` (the same
  line as in step 1), `scripts/lint.sh` (`lint: ok`) and `scripts/difftest.sh` (the same count) pass.
- **Done in session 198.** The four guards of `Glob.basenameTokens`, `basenamePrefix`, `basenameSuffix` and
  `componentLiteral` use `matches` (comment in `Glob.lean`; `Glob.ext` and `Glob.suffix` unchanged). The three theorems
  are in `LeangrepProofs/Globset/Glob.lean` as printed, with helpers `basenameTokens_tokens`, `no_sep_of_matches`,
  `split_unique`, `matches_run_append_of`; guards print `[propext, Classical.choice, Quot.sound]`. Gate and counts in
  PROGRESS.md session 198: no case over 8% slower.

### P13.19 `[x]` The extractors mean what P13.20 will use them for
- Depends on: P13.18b (Q-26 was answered yes, A-26, so nothing else waits).
- The statements P13.20 rests on: each extractor of P13.18, in terms of the functions the
  strategies will call (`Pathutil.lastComponent`, `Strategy.startsWith`, `Strategy.endsWith`).
  No path is excluded. This is the user's condition for the strategies (A-25): proved against
  `Matches` before any search uses them.
- These statements elaborate against a tree that has P13.18's functions; session 159 ran each
  (0 of 5,190, 5,190 and 224,900 claims in `extractorTests`). In
  `LeangrepProofs/Globset/Glob.lean`, exactly:
  ```lean
  /-- `**/lit*`: exactly the paths whose text after the last `/` starts with `lit`. No hypothesis on
  the path: `lastComponent` gives a last component `..` as it is (run: 0 of 11,096, `..` included). -/
  theorem basenamePrefix_spec (g : Glob) (lit : String) (h : g.basenamePrefix = some lit) (p : ByteArray) :
      GlobMatches g p ↔ Strategy.startsWith lit.toUTF8 (Pathutil.lastComponent p) = true := by sorry

  /-- `**/*lit`: exactly the paths whose text after the last `/` ends with `lit` (run: 0 of 13,870). -/
  theorem basenameSuffix_spec (g : Glob) (lit : String) (h : g.basenameSuffix = some lit) (p : ByteArray) :
      GlobMatches g p ↔ Strategy.endsWith lit.toUTF8 (Pathutil.lastComponent p) = true := by sorry

  /-- `**/lit…`: a path that matches has `lit` at the start of a component (run: 0 of 45,771). The
  strategy tries the glob's regex only at such paths, so it loses no match. -/
  theorem componentLiteral_spec (g : Glob) (lit : String) (h : g.componentLiteral = some lit) (p : ByteArray)
      (hm : GlobMatches g p) :
      ∃ s, s ≤ p.size ∧ (s = 0 ∨ p[s - 1]! = 47) ∧ Strategy.startsWith lit.toUTF8 (p.extract s p.size) = true := by sorry
  ```
- Lemmas, in order: `startsWith_iff : Strategy.startsWith a b = true ↔ a.data.toList <+: b.data.toList`
  and `endsWith_iff` with `<:+` (`List.all` over `List.range`, then `List.ext_getElem`);
  `afterLastSlash_spec`: with `k := Pathutil.afterLastSlash p p.size`, `k ≤ p.size`, no byte 47
  at an index from `k` on, and `k = 0` or `p[k - 1]! = 47` (induction on the second argument,
  stated for every `i ≤ p.size`); from it `lastComponent_split`: `p.data.toList = pre ++
  (Pathutil.lastComponent p).data.toList` with `pre` empty or ending in 47 and no 47 after it;
  `basenamePrefix_tokens`, `basenameSuffix_tokens`, `componentLiteral_tokens`: what each
  extractor's `some lit` says about `g.basenameTokens` or `g.tokens`, with `litBytes … = some
  lit.toUTF8.data.toList` (`literalString_eq` of P13.17); then the three theorems from
  `basePrefix_spec`, `baseSuffix_spec` and `component_necessary` of P13.18. In the first two,
  `g.tokens = #[.recursivePrefix]` is impossible (`basenameTokens` needs a non-empty `rest`).
- Done when: the three theorems are in the module as printed, each with its guard; `lake build`
  passes; `scripts/lint.sh` prints `lint: ok`.
- **Done in session 199.** `basenamePrefix_spec`, `basenameSuffix_spec` and `componentLiteral_spec` are in
  `LeangrepProofs/Globset/Glob.lean` as printed, each with its guard (`[propext, Classical.choice, Quot.sound]`). Helpers:
  `startsWith_iff`, `endsWith_iff`, `afterLastSlash_spec`, `extract_toList`, `lastComponent_split`, `basenamePrefix_tokens`,
  `basenameSuffix_tokens`, `componentLiteral_tokens`, `matches_basename`. No file under `Leangrep/` changed.

### P13.20 `[x]` Use the three strategies; the benchmark gate
- Depends on: P13.19, P13.5.
- `GlobSet` answers `**/lit*`, `**/*lit` and `**/lit…` without a search per glob. Today each
  such glob is a regex-strategy glob: one PikeVM search for every path the walk asks about
  (`walk_ignore_rules`: 600 of its 1,000 rules, 99% of its time; PR-15 finding 6). **These
  strategies are not Rust's** (CLAUDE.md rule 5): log the reason in PROGRESS.md and in both
  module headers ("rg matches a glob set with one multi-pattern regex and an overlapping search
  on its lazy DFA; the port has no overlapping search, and a regex per glob per path is 100
  times rg; A-25").
- The answers must not change (A-25: "the correct values for any search"). **Proved before
  this task**: what each of the three shapes means, for every path (P13.19), and that
  `prefixIds` and `suffixIds`, which all three call, return every needle at one end (P13.5).
  **Tested, not proved, when this task ships**: that the glob's regex decides `Matches` (it
  stays so: P13.17); and the set's bookkeeping, that is `GlobSet.new` filing each glob under
  its strategy, the `lits[id]` lookup, the sort and the removal of repeats, until P13.15's
  tasks prove it. The tests for those: this task's `tokenStrategyTests` (the set against one
  regex per glob) and the case file below against rg. Session 159 built exactly this text in a
  scratch worktree: `lake test` and `scripts/difftest.sh` passed, the case file's 32 cases
  included.
- Port changes (rule 7), each a definition replaced by the text printed:
  1. `Leangrep/Globset/Glob.lean`: `MatchStrategy` and `MatchStrategy.new` become exactly:
     ```lean
     /-- `MatchStrategy`: how a glob can be matched without its regex. -/
     inductive MatchStrategy where
       | literal (lit : String)
       | basenameLiteral (lit : String)
       | extension (ext : String)
       | prefix (pre : String)
       /-- `component`: the suffix starts with `/` and must also match a whole path without it. -/
       | suffix (suffix : String) (component : Bool)
       | requiredExtension (ext : String)
       /-- Not Rust's: the text after the last `/` starts with `lit`. -/
       | basenamePrefix (lit : String)
       /-- Not Rust's: the text after the last `/` ends with `lit`. -/
       | basenameSuffix (lit : String)
       /-- Not Rust's: `lit` must start a path component; the glob's regex confirms. -/
       | component (lit : String)
       | regex
       deriving BEq, Repr

     /-- `MatchStrategy::new`. -/
     def MatchStrategy.new (g : Glob) : MatchStrategy :=
       if let some lit := g.basenameLiteral then .basenameLiteral lit
       else if let some lit := g.literal then .literal lit
       else if let some ext := g.ext then .extension ext
       else if let some pre := g.prefix then .prefix pre
       else if let some sc := g.suffix then .suffix sc.1 sc.2
       -- The three below are not Rust's. They take globs that Rust leaves to a regex.
       else if let some lit := g.basenamePrefix then .basenamePrefix lit
       else if let some lit := g.basenameSuffix then .basenameSuffix lit
       else if let some ext := g.requiredExt then .requiredExtension ext
       else if let some lit := g.componentLiteral then .component lit
       else .regex
     ```
     **The order is load-bearing** (PR-15 finding 4: `Glob.prefix` and `Glob.suffix` also
     answer for an all-literal glob, and only the literal strategies standing first keep them
     right). The three new lines stand after every strategy of Rust's that is exact, and
     `component` after `requiredExtension`: they take only globs that were `.regex` or
     `.requiredExtension` before.
  2. `Leangrep/Globset.lean`: the inductive `Strategy` becomes exactly:
     ```lean
     /-- One match strategy of a `GlobSet` (`GlobSetMatchStrategy`); each holds the glob indices it
     answers for. The maps stand in for Rust's `fnv::HashMap`. -/
     inductive Strategy where
       | literal (m : Std.HashMap ByteArray (Array Nat))
       | basenameLiteral (m : Std.HashMap ByteArray (Array Nat))
       | extension (m : Std.HashMap ByteArray (Array Nat))
       /-- `lits` in order, with the glob index of each; `rk` indexes them (`RabinKarp.new`). -/
       | prefix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
       /-- As `prefix`, with `rk` from `RabinKarp.newSuffix`. -/
       | suffix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
       | requiredExtension (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)))
       /-- Not Rust's (PLAN.md P13.20): as `prefix`, asked about the text after the path's last `/`. -/
       | basenamePrefix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
       /-- Not Rust's: as `suffix`, asked about the text after the path's last `/`. -/
       | basenameSuffix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
       /-- Not Rust's: each literal with its glob's index and regex; `rk` indexes the literals. A glob
       is tried only on a path that has its literal at the start of a component. -/
       | component (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : AhoCorasick.Packed.RabinKarp)
       -- ponytail: one regex per glob, linear in their number; one multi-pattern regex with
       -- `which_overlapping_matches` needs an overlapping PikeVM search (not planned)
       | regex (regexes : Array (Nat × Meta.Regex))
       deriving Inhabited
     ```
  3. In `namespace Strategy`, everything from the doc comment of `isMatch` to the end of
     `matchesInto` becomes exactly (`startsWith`, `endsWith` and `isMatchRe` above it stay):
     ```lean
     /-- The globs of a `component` strategy that match: at each component start of the path, the
     literals that begin there, each confirmed by its glob's regex.
     -- ponytail: a glob whose literal starts two components is searched twice and its index pushed
     -- twice (`matchesCandidate` removes the repeat); collect the IDs first if a profile shows it. -/
     def componentInto (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : AhoCorasick.Packed.RabinKarp)
         (c : Candidate) (out : Array Nat) : Array Nat :=
       let p := c.path
       let at_ (s : Nat) (out : Array Nat) : Array Nat :=
         (rk.prefixIds (p.extract s p.size)).foldl (init := out) fun out id =>
           if isMatchRe lits[id]!.2.2 c then out.push lits[id]!.2.1 else out
       (List.range p.size).foldl (init := at_ 0 out) fun out j =>
         if p[j]! == '/'.toUInt8 then at_ (j + 1) out else out

     /-- `GlobSetMatchStrategy::is_match`. -/
     def isMatch (s : Strategy) (c : Candidate) : Bool :=
       match s with
       | .literal m => m.contains c.path
       | .basenameLiteral m => !c.basename.isEmpty && m.contains c.basename
       | .extension m => !c.ext.isEmpty && m.contains c.ext
       | .prefix _ rk => !(rk.prefixIds c.path).isEmpty
       | .suffix _ rk => !(rk.suffixIds c.path).isEmpty
       | .requiredExtension m =>
         !c.ext.isEmpty && (m.getD c.ext #[]).any fun (_, re) => isMatchRe re c
       | .basenamePrefix _ rk => !(rk.prefixIds (Pathutil.lastComponent c.path)).isEmpty
       | .basenameSuffix _ rk => !(rk.suffixIds (Pathutil.lastComponent c.path)).isEmpty
       | .component lits rk => !(componentInto lits rk c #[]).isEmpty
       | .regex rs => rs.any fun (_, re) => isMatchRe re c

     /-- `GlobSetMatchStrategy::matches_all`. -/
     def matchesAll (s : Strategy) (c : Candidate) : Bool :=
       match s with
       | .literal m | .basenameLiteral m | .extension m => m.size == 1 && s.isMatch c
       -- the IDs are distinct, so all of them match when their number is the needles'
       | .prefix lits rk => (rk.prefixIds c.path).size == lits.size
       | .suffix lits rk => (rk.suffixIds c.path).size == lits.size
       | .requiredExtension m =>
         !c.ext.isEmpty && match m.get? c.ext with
           | none => false
           | some rs => rs.all fun (_, re) => isMatchRe re c
       | .basenamePrefix lits rk => (rk.prefixIds (Pathutil.lastComponent c.path)).size == lits.size
       | .basenameSuffix lits rk => (rk.suffixIds (Pathutil.lastComponent c.path)).size == lits.size
       | .component lits _ => lits.all fun (_, _, re) => isMatchRe re c
       | .regex rs => rs.all fun (_, re) => isMatchRe re c

     /-- `GlobSetMatchStrategy::matches_into`: the indices of the globs this strategy matches. -/
     def matchesInto (s : Strategy) (c : Candidate) (out : Array Nat) : Array Nat :=
       match s with
       | .literal m => out ++ m.getD c.path #[]
       | .basenameLiteral m => if c.basename.isEmpty then out else out ++ m.getD c.basename #[]
       | .extension m => if c.ext.isEmpty then out else out ++ m.getD c.ext #[]
       | .prefix lits rk => (rk.prefixIds c.path).foldl (init := out) fun out id => out.push lits[id]!.2
       | .suffix lits rk => (rk.suffixIds c.path).foldl (init := out) fun out id => out.push lits[id]!.2
       | .requiredExtension m =>
         if c.ext.isEmpty then out
         else (m.getD c.ext #[]).foldl (init := out) fun out (i, re) =>
           if isMatchRe re c then out.push i else out
       | .basenamePrefix lits rk =>
         (rk.prefixIds (Pathutil.lastComponent c.path)).foldl (init := out) fun out id => out.push lits[id]!.2
       | .basenameSuffix lits rk =>
         (rk.suffixIds (Pathutil.lastComponent c.path)).foldl (init := out) fun out id => out.push lits[id]!.2
       | .component lits rk => componentInto lits rk c out
       | .regex rs => rs.foldl (init := out) fun out (i, re) =>
         if isMatchRe re c then out.push i else out
     ```
  4. `GlobSet.new` becomes exactly:
     ```lean
     /-- `GlobSet::new`. A regex that fails to build is an error with no glob, as Rust's
     `new_regex_set` gives; a required extension's regex keeps its glob (`new_regex`). -/
     def new (globs : Array Glob) : Except Error GlobSet := do
       if globs.isEmpty then return empty
       let mut lits : Std.HashMap ByteArray (Array Nat) := {}
       let mut baseLits : Std.HashMap ByteArray (Array Nat) := {}
       let mut exts : Std.HashMap ByteArray (Array Nat) := {}
       let mut prefixes : Array (ByteArray × Nat) := #[]
       let mut suffixes : Array (ByteArray × Nat) := #[]
       let mut requiredExts : Std.HashMap ByteArray (Array (Nat × String)) := {}
       let mut basePrefixes : Array (ByteArray × Nat) := #[]
       let mut baseSuffixes : Array (ByteArray × Nat) := #[]
       let mut components : Array (ByteArray × Nat × String) := #[]
       let mut regexes : Array (Nat × String) := #[]
       for h : i in [0:globs.size] do
         let g := globs[i]
         match MatchStrategy.new g with
         | .literal lit => lits := addTo lits lit i
         | .basenameLiteral lit => baseLits := addTo baseLits lit i
         | .extension ext => exts := addTo exts ext i
         | .prefix pre => prefixes := prefixes.push (pre.toUTF8, i)
         | .suffix suffix component =>
           -- `**/foo/bar` also matches the path `foo/bar`, which has no `/` before it.
           if component then lits := addTo lits (suffix.drop 1).toString i
           suffixes := suffixes.push (suffix.toUTF8, i)
         | .requiredExtension ext =>
           requiredExts := requiredExts.alter ext.toUTF8 fun v => some ((v.getD #[]).push (i, g.regex))
         | .basenamePrefix lit => basePrefixes := basePrefixes.push (lit.toUTF8, i)
         | .basenameSuffix lit => baseSuffixes := baseSuffixes.push (lit.toUTF8, i)
         | .component lit => components := components.push (lit.toUTF8, i, g.regex)
         | .regex => regexes := regexes.push (i, g.regex)
       let mut strats : Array Strategy := #[]
       -- Only the populated strategies, in Rust's order.
       if !exts.isEmpty then strats := strats.push (.extension exts)
       if !baseLits.isEmpty then strats := strats.push (.basenameLiteral baseLits)
       if !lits.isEmpty then strats := strats.push (.literal lits)
       if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (suffixes.map (·.1)) then
         strats := strats.push (.suffix suffixes rk)
       if let some rk := AhoCorasick.Packed.RabinKarp.new (prefixes.map (·.1)) then
         strats := strats.push (.prefix prefixes rk)
       if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (baseSuffixes.map (·.1)) then
         strats := strats.push (.basenameSuffix baseSuffixes rk)
       if let some rk := AhoCorasick.Packed.RabinKarp.new (basePrefixes.map (·.1)) then
         strats := strats.push (.basenamePrefix basePrefixes rk)
       if !requiredExts.isEmpty then
         let mut m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)) := {}
         for (ext, rs) in requiredExts.toList do
           let mut compiled := #[]
           for (i, re) in rs do compiled := compiled.push (i, ← newRegex re)
           m := m.insert ext compiled
         strats := strats.push (.requiredExtension m)
       if let some rk := AhoCorasick.Packed.RabinKarp.new (components.map (·.1)) then
         let compiled ← components.mapM fun (lit, i, re) =>
           (newRegex re).mapError (fun e => { e with glob := none }) |>.map (lit, i, ·)
         strats := strats.push (.component compiled rk)
       if !regexes.isEmpty then
         let rs ← regexes.mapM fun (i, re) =>
           (newRegex re).mapError (fun e => { e with glob := none }) |>.map (i, ·)
         strats := strats.push (.regex rs)
       return { len := globs.size, strats }
     ```
- Do:
  1. **Tests first, and see them fail to build**, then make the changes above. In
     `Tests/Glob.lean`, in `strategyTests`, the lines from `let mut seen` to the end of `idx`
     become exactly:
     ```lean
       let mut seen : Array Bool := Array.replicate 10 false
       let idx : MatchStrategy → Nat
         | .literal _ => 0 | .basenameLiteral _ => 1 | .extension _ => 2 | .prefix _ => 3
         | .suffix _ _ => 4 | .requiredExtension _ => 5 | .regex => 6
         -- P13.20's three: `tokenStrategyTests` requires them, this test only Rust's seven
         | .basenamePrefix _ => 7 | .basenameSuffix _ => 8 | .component _ => 9
     ```
     and its last check becomes
     `check s!"strategies: every strategy exercised {seen}" ((seen.extract 0 7).all fun b => b)`
     (Rust's seven are still required there; the new three are required by the test below, which
     also has paths ending in `..`, where `strategyTests`' fixed-seed stream must not go: adding
     a fragment to it moves the stream onto Rust's own gap). Before `def run`, add exactly:
     ```lean
     /-- P13.20: the three strategies that are not Rust's (basename prefix, basename suffix, a
     literal at a component start) against one regex per glob, under gitignore's options. Words over
     `a`, `b`, `.`; paths over those and `/`, so they end in `/`, in `.` and in `..`, are empty, and
     hold a needle at a component start, inside a component, and twice. Unlike Rust's basename and
     extension strategies, these must agree with the regex on a path ending in `..` too. -/
     def tokenStrategyTests : TestM Unit := do
       let mut g : Rng := {}
       let word (alpha : Array String) (g : Rng) (maxLen : Nat) : String × Rng := Id.run do
         let (n, g) := g.below maxLen
         let mut g := g
         let mut w := ""
         for _ in [0:n + 1] do
           let (i, g1) := g.below alpha.size
           g := g1
           w := w ++ alpha[i]!
         return (w, g)
       let opts : GlobOptions := { literalSeparator := true, backslashEscape := true, allowUnclosedClass := true }
       let mut pairs := 0
       let mut dotdot := 0
       let mut hits := 0
       let mut nPre := 0
       let mut nSuf := 0
       let mut nComp := 0
       for _ in [0:700] do
         let (nGlobs, g1) := g.below 8
         g := g1
         let mut globs : Array Glob := #[]
         for _ in [0:nGlobs + 1] do
           let (w, g1) := word #["a", "b", "."] g 3
           let (kind, g2) := g1.below 4
           g := g2
           let pat := match kind with
             | 0 => "**/" ++ w ++ "*" | 1 => "**/*" ++ w
             | 2 => "**/" ++ w ++ "/*" | _ => "**/" ++ w ++ "*b"
           if let .ok gl := GlobBuilder.build { glob := pat, opts } then
             -- `**/*.a` is Rust's extension strategy, which has its own gap on `..`: not this test's
             match MatchStrategy.new gl with
             | .basenamePrefix _ => nPre := nPre + 1; globs := globs.push gl
             | .basenameSuffix _ => nSuf := nSuf + 1; globs := globs.push gl
             | .component _ => nComp := nComp + 1; globs := globs.push gl
             | _ => pure ()
         let .ok set := GlobSet.new globs
           | fail "tokenstrategies" "GlobSet.new failed"; continue
         let ms := globs.map (·.compileMatcher)
         for _ in [0:20] do
           let (path, g1) := word #["a", "b", ".", "/"] g 7
           let (path, g1) := if path.length % 5 == 0 then ("", g1) else (path, g1)
           g := g1
           let want := (Array.range ms.size).filter fun i => ms[i]!.isMatch path
           pairs := pairs + 1
           hits := hits + want.size
           if path == ".." || path.endsWith "/.." then dotdot := dotdot + 1
           if set.«matches» path != want || set.isMatch path != !want.isEmpty then
             fail "tokenstrategies" s!"globs {globs.map (·.glob)} path {path}: set {set.«matches» path}, regexes {want}"
           if globs.size == 1 && set.matchesAll path != !want.isEmpty then
             fail "tokenstrategies" s!"matchesAll: globs {globs.map (·.glob)} path {path}"
       check s!"tokenstrategies: {pairs} pairs, {hits} matching (glob, path), {dotdot} paths ending in .."
         (pairs ≥ 10000 && hits ≥ 2000 && dotdot ≥ 200)
       check s!"tokenstrategies: {nPre} basename-prefix, {nSuf} basename-suffix, {nComp} component globs"
         (nPre > 500 && nSuf > 300 && nComp > 500)
     ```
     Call `tokenStrategyTests` in `run`, after `extractorTests`.
  2. **The case file.** Create `testdata/diff/globsets.sh` with exactly this content (each
     `file` line ends with a line that holds only `'`):
     ```sh
     # Phase 13 (P13.20): ignore rules and -g globs that globset answers with the three strategies
     # that are not Rust's: a basename prefix (`w*`), a basename suffix (`*w`), and a literal at the
     # start of a path component (`**/w/...`). Each stands beside the rules that must still win or
     # lose against it. The oracle is rg: no expected output is written here (TESTING.md).

     scratch
     file build.log 'needle
     '
     file build/out.txt 'needle
     '
     file src/build.rs 'needle
     '
     file src/rebuild 'needle
     '
     file src/buildings/a.c 'needle
     '
     file src/buildings/a.h 'needle
     '
     file src/buildings/a.txt 'needle
     '
     file src/buildings/buildings/c.c 'needle
     '
     file src/deep/buildings/b.c 'needle
     '
     file notes~ 'needle
     '
     file src/notes~ 'needle
     '
     file src/~notes 'needle
     '
     file tmp 'needle
     '
     file tmpfile 'needle
     '
     file src/tmp/x 'needle
     '
     file café 'needle
     '
     file écrit.txt 'needle
     '
     file été/x.c 'needle
     '
     file src/été/y.h 'needle
     '

     # No rules: the list every case below cuts from.
     t --files

     # A basename prefix; a `!` rule after it wins, before it loses; a directory-only form; an
     # anchored form (not a basename rule: a control).
     file .ignore 'build*
     '
     t --files
     t -c needle
     file .ignore 'build*
     !build.rs
     '
     t --files
     file .ignore '!build.rs
     build*
     '
     t --files
     file .ignore 'build*/
     '
     t --files
     file .ignore '/build*
     '
     t --files
     file .ignore 'build*
     buil*
     !buildings
     '
     t --files

     # A basename suffix; with an extension rule beside it; a name equal to the literal.
     file .ignore '*~
     '
     t --files
     file .ignore '*~
     !src/notes~
     '
     t --files
     file .ignore '*.log
     *g
     '
     t --files
     file .ignore 'tmp*
     '
     t --files
     file .ignore '*tmp
     '
     t --files
     file .ignore '*tmp/
     '
     t --files

     # A literal at the start of a component: once in a path, twice, and never.
     file .ignore '**/buildings/*.[ch]
     '
     t --files
     t -l needle
     file .ignore '**/buildings/*
     !**/buildings/*.txt
     '
     t --files
     file .ignore '**/src/**/b.c
     **/build?rs
     '
     t --files
     file .ignore '**/nothing/*.c
     '
     t --files

     # Names that are not ASCII.
     file .ignore 'é*
     '
     t --files
     file .ignore '*é
     '
     t --files
     file .ignore '**/été/*.[ch]
     '
     t --files

     # The same globs as overrides (-g), where a match keeps a file and `!` drops it; and with
     # --iglob, which leaves every glob to its regex (a control).
     file .ignore ''
     t --files -g 'build*'
     t --files -g '!build*'
     t --files -g '*~'
     t --files -g '!*~' -g '!tmp*'
     t --files -g '**/buildings/*.[ch]'
     t --files -g '!**/buildings/*.[ch]'
     t --files -g 'é*'
     t --files --iglob 'BUILD*'
     t --files --iglob '!*TMP'
     t -c needle -g 'tmp*'
     ```
     `scripts/difftest.sh testdata/diff/globsets.sh` must print `difftest: 32 passed, 0 failed`
     before the port changes and after them (the oracle is rg; the port already agrees). Add
     `globsets.sh` to TESTING.md's list of case files.
  3. Run the four commands.
  4. **The gate** (rule 7), with the binary copied before the port changes as the base:
     `walk_ignore_rules walk_ignore_strategies walk_ignore_suffix walk_many_roots tree_files
     tree_files_pipe tree_type`. Session 159, on a loaded machine (load average 10), best of
     five in ms, base then new, with rg beside:

     | Case | Base | New | rg |
     |---|---|---|---|
     | `walk_ignore_rules` | 3,867 | 49 | 29 |
     | `walk_ignore_strategies` | 25 | 22 | 10 |
     | `walk_ignore_suffix` | 25 | 23 | 11 |
     | `walk_many_roots` | 23 | 22 | 10 |
     | `tree_files` | 22 | 19 | 10 |
     | `tree_files_pipe` | 22 | 19 | 9 |
     | `tree_type` | 51 | 48 | 13 |

     Every case must say `ok`, none may be more than 8% slower than the base, and
     `walk_ignore_rules` must be under 150 ms. What is left of it over
     `walk_ignore_strategies` is start-up: the 200 `**/w/*.[ch]` rules each compile a regex in
     `GlobSet.new`, as rg's own 29 ms against 10 shows for its regex set.
  5. PROGRESS.md "Performance notes": the note "A new cache per `meta` search" says globset's
     regex strategy is one search per path; add what this task changed and the new time.
- Done when: the four commands pass, `scripts/difftest.sh` with 32 cases more than before the
  task; `lake test -- glob` passes with `tokenStrategyTests` in it; the gate holds and both
  runs are in PROGRESS.md; the deviation from Rust is in PROGRESS.md and in the headers of
  `Glob.lean` and `Globset.lean`.
- Result (session 200): the printed text compiled on this tree unchanged. `lake test -- glob` 1,252 passed (with
  `tokenStrategyTests`); `scripts/difftest.sh` 2,838 passed (2,806 + the 32 cases of `globsets.sh`); the gate: every case
  `ok`, none slower than the base, `walk_ignore_rules` 3,045 ms to 44 ms. Details in PROGRESS.md session 200.

### P13.13 `[x]` Prefilter contracts: the first lemma, and the tasks after it
- Depends on: P13.4, P13.9.
- PR-14 candidate 3. A prefilter has three kinds of caller, and each needs a different fact:
  `Meta.Pre.search` returns the prefilter's span as the match, so it needs the exact
  leftmost-first span; `PikeVM.searchLoop` and `Hybrid.Search.findFwdImp`/`fwdAfter` read only
  `span.start`, so they need "no needle occurs before the candidate, and `none` means none
  occurs" (false positives are harmless); grep-regex's inner-literal regex needs "a line that
  matches contains a candidate", which `Core.findByLineFast` then confirms with the main regex.
- These statements elaborate but **have not been run** (`open Leangrep.RegexAutomata
  Leangrep.RegexAutomata.Util`):
  ```lean
  /-- A needle occurs in `hay` at `p`, inside `span`. -/
  def OccursIn (needle hay : ByteArray) (span : Span) (p : Nat) : Prop :=
    span.start ≤ p ∧ p + needle.size ≤ min span.end hay.size ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!

  /-- (a) Exact, for `Pre`: the span of the leftmost occurrence, and of the first needle there.
  (Session 201, P13.26: the statement below is the proved one, with `hsz` and `hTW`.) -/
  theorem Choice.find_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry

  /-- (b) Candidate, for `Core` (the PikeVM and the lazy DFA read only `sp.start`): no needle
  occurs before the candidate, and `none` means no needle occurs at all.
  (Session 202, P13.27: the statement below is the proved one, with `hsz` and `hTW`.) -/
  theorem Choice.find_sound_skip (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span : Span) (p id : Nat)
      (hid : id < needles.size) (hocc : OccursIn needles[id]! hay span p)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
      ∃ sp, c.find hay span = some sp ∧ sp.start ≤ p := by sorry
  ```
- Do: (1) run both statements: an executable form in `automata-prefilter`, for every `Choice`
  the suite builds (`memchr`, `memchr2`, `memchr3`, `memmem`, `byteSet`, `rabinKarp`), on its
  fixed-seed inputs, with spans that start and end inside the haystack; a mismatch is rule 2.
  (2) Prove the `.memchr` case of `find_exact` as its own lemma, `Choice.find_memchr_exact`
  (from `memchr_eq_some_iff`; it needs `haystack.size < USize.size`, so the general statement
  will need that hypothesis too: propose the amended statement, rule 1). (3) Write the tasks
  that follow, each one `Choice` constructor or one caller: `.memchr2`/`.memchr3`, `.byteSet`
  (`byteSetFind` is already total), `.rabinKarp` (from P13.4, and P13.7 once P13.8 is done),
  `.memmem` relative to the hypothesis `Finder.find = memmem.findNaive` (Two-Way is not proved),
  the two assembled theorems, and the soundness of `memmem.Prefilter.find` (the packed pair:
  `partial`, to be made total; "a candidate is not after the first occurrence").
- Done when: the executable check is in `automata-prefilter` and passes; `Choice.find_memchr_exact`
  is proved, with its guard; the following tasks are written here with statements that
  elaborate and were run; the proposal for the size hypothesis is in DECISIONS.md part 3.
- Result (session 173): `prefilterContracts` in `Tests/AutomataPrefilter.lean` runs the printed `OccursIn`,
  `find_exact` and `find_sound_skip` on every `Choice` the suite builds (0 mismatches; counts in the tasks below and
  in PROGRESS.md); `Choice.find_memchr_exact` is proved in `LeangrepProofs/RegexAutomata/Util/Prefilter.lean`, with
  `hb : c = .memchr b` (keeps `find_exact`'s conclusion word for word) and `hsz` added; the tasks that follow are
  P13.22 to P13.29 (directly below, in file order); the proposal is DECISIONS.md PR-17 and Q-27 (the two assembled
  theorems, P13.26 and P13.27, waited for the answer, which came in session 195: yes, option A, A-26; every other new task did not). The printed statements above are
  unchanged. Evidence, not a dependency: `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.13/`.

### P13.22 `[x]` `.memchr2` and `.memchr3`: `find` is the exact span
- Depends on: P13.13 (its module `LeangrepProofs/RegexAutomata/Util/Prefilter.lean`, `OccursIn`, and
  `Choice.new_eq_memchr` with `Choice.find_memchr_exact`, which this task copies and extends).
- Written in session 173 (P13.13). The statements are `find_exact` of P13.13 with the choice restricted to
  `.memchr2` (`.memchr3`), as P13.13 did for `.memchr`: `c` stays the variable, `hb : c = .memchr2 b1 b2` restricts
  it, so the conclusion is `find_exact`'s word for word and P13.26 is `cases c`. `hsz` is added, for
  `memchr2_eq_some_iff` and `memchr3_eq_some_iff` (P13.9). These are new statements, not amended printed ones,
  so this task does not wait for Q-27.
- Run first (rule 3): `prefilterContracts` in `Tests/AutomataPrefilter.lean` (P13.13, in the suite since session 173) runs the printed right-hand side (`FindExactRhs`, the text after the `↔`, with `OccursIn` as printed) against `c.find hay span = some sp` for every `sp` in a box, through `Choice.new`; its filter `choiceKind c != ctor` is the `hb` of the statement below. Session 173, 300 needle sets of each, 0 mismatches: `contracts/memchr2`: `find_exact` 641,600 comparisons (2,590 with the right side true), 0 mismatches; `find_sound_skip` 4,599 comparisons (123,721 vacuous), 0 mismatches; `contracts/memchr3`: `find_exact` 653,440 comparisons (3,230 with the right side true), 0 mismatches; `find_sound_skip` 7,079 comparisons (188,953 vacuous), 0 mismatches.
  Nothing to add; check that `lake test -- automata-prefilter` prints those two lines before proving.
- Statements, exactly (`namespace Leangrep.RegexAutomata.Util`, in `LeangrepProofs/RegexAutomata/Util/Prefilter.lean`
  after `Choice.find_memchr_exact`; they elaborate, with `sorry`, against the tree at `6743841` plus P13.13):
  ```lean
  theorem Choice.find_memchr2_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (b1 b2 : UInt8) (hb : c = .memchr2 b1 b2)
      (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry

  theorem Choice.find_memchr3_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (b1 b2 b3 : UInt8) (hb : c = .memchr3 b1 b2 b3)
      (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry
  ```
- How (the method is `Choice.find_memchr_exact`'s proof in the same file; read it first):
  1. What `Choice.new` says when it returns `.memchr2 b1 b2` (`.memchr3 ..`): `needles.size = 2` (3), every needle has
     one byte, `needles[0]![0]! = b1`, `needles[1]![0]! = b2` (and `needles[2]![0]! = b3`). Same shape as
     `Choice.new_eq_memchr`: unfold `Choice.new`, `split` on the emptiness test, rewrite `<|>` with
     `Option.orElse_eq_orElse`, `Option.orElse_eq_or`, `Option.some_or`, `Option.none_or`, and show that the
     alternatives that come first (`memchrNew`, and for `.memchr3` also `memchr2New`) give a different constructor.
     `memchr2New_ne` and `memchr3New_ne` of P13.13 are `private` and about `.memchr`; state the ones you need.
     `guard` is `simp [guard, hg, failure_none]` (P13.13's `failure_none`).
  2. `OccursIn` for a one-byte needle is `occursIn_single` (P13.13).
  3. `memchr2_eq_some_iff` gives `IsFirst (fun x => x == b1 || x == b2) hay span.start (min span.end hay.size) i`.
     The needle `id` of the span is 0 when `hay[i]! = b1` and 1 otherwise (for `.memchr3`, 0, 1 or 2); the last
     conjunct of the statement (`∀ id' < id, ¬ OccursIn ..`) is where the order matters, and where equal bytes
     (`b1 = b2` is possible: needles `a`, `a`) must still give `id = 0`.
  4. Both directions as in P13.13: forward, the span is `⟨i, i + 1⟩` and `IsFirst` gives the earlier-occurrence
     conjunct; backward, `memchr2_eq_some_iff` with `IsFirst` rebuilt from the hypotheses, then `cases sp`.
- Done when: `Choice.find_memchr2_exact` and `Choice.find_memchr3_exact` are proved as printed, each with its axiom
  guard (`Leangrep.RegexAutomata.Util.Choice.find_memchr2_exact`, and so on); `lake build`, `lake test`,
  `scripts/difftest.sh`, `scripts/lint.sh` pass; nothing under `Leangrep/` changes.

### P13.23 `[x]` `.byteSet`: `find` is the exact span
- Depends on: P13.13.
- `.byteSet set` is built for any number of one-byte needles that no earlier alternative took (four or more:
  `memchr2New` and `memchr3New` accept duplicates, so a set of two or three one-byte needles is never a `byteSet`;
  `Choice.new` tries `memchr`, `memchr2`, `memchr3`, `memmem` first).
  `find` is `byteSetFind set hay span.start (min span.end hay.size)`, a plain total loop: **no `hsz`**, so the
  statement is `find_exact`'s with `hb` only, and it does not depend on PR-17.
- Run first (rule 3): `prefilterContracts` in `Tests/AutomataPrefilter.lean` (P13.13, in the suite since session 173) runs the printed right-hand side (`FindExactRhs`, the text after the `↔`, with `OccursIn` as printed) against `c.find hay span = some sp` for every `sp` in a box, through `Choice.new`; its filter `choiceKind c != ctor` is the `hb` of the statement below. Session 173, 300 needle sets of 4 to 7 one-byte needles over `a` to `f`, 0 mismatches:
  `contracts/byteSet`: `find_exact` 655,280 comparisons (3,847 with the right side true), 0 mismatches; `find_sound_skip` 13,581 comparisons (353,411 vacuous), 0 mismatches.
- Statement, exactly (same file, after P13.22's):
  ```lean
  theorem Choice.find_byteSet_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (set : ByteArray) (hb : c = .byteSet set)
      (hay : ByteArray) (span sp : Span) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry
  ```
- How:
  1. `byteSetFind` by induction on `stop - start` (`rw [Choice.byteSetFind]`, pattern of "Proof patterns"): it returns
     `some i` exactly when `start ≤ i < stop`, `set[hay[i]!.toNat]! != 0`, and no earlier index in `[start, i)` has a
     byte in the set. Helper `byteSetFind_eq_some_iff` (state it yourself; it is free).
  2. What `Choice.new` says when it returns `.byteSet set`: every needle has one byte, and `set` is the fold of
     `set!` over the needles' first bytes from 256 zeros, so `set.size = 256` and `set[b.toNat]! ≠ 0` exactly when
     some needle `id` has `needles[id]![0]! = b`. `offsetSet_foldl` and `offsetSet_spec`
     (`LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, P13.7) prove the same for `offsetSet`, a fold of the same
     shape: copy them. The earlier alternatives (`memchrNew`, `memchr2New`, `memchr3New`, `memmemNew`) give other
     constructors; as in P13.22 step 1.
  3. The needle of the span is the first `id` whose byte is `hay[i]!`: by `Nat.rec` or `Array` induction on `id`
     (state `∃ id, id < needles.size ∧ needles[id]![0]! = b` as a first-index fact; core has no `Nat.find`, so this
     task adds `exists_least` to `LeangrepProofs/Basic.lean` as printed in P13.27's "How", step 1, compiled there; P13.27
     reuses it and does not add it again).
  4. Both directions as in P13.13, with `byteSetFind_eq_some_iff` in place of `memchr_eq_some_iff` and
     `occursIn_single`.
- Done when: `Choice.find_byteSet_exact` is proved as printed, with its axiom guard; the four commands pass; nothing
  under `Leangrep/` changes.

### P13.24 `[x]` `.rabinKarp`: `find` is the exact span
- Depends on: P13.13, P13.4 (`findAt_spec`), P13.7 (`findAtSkip_eq`, `Skip.new_wf`); P13.8 is done, so `find` runs
  `findAtSkip` when the table exists and `findAt` otherwise.
- `.rabinKarp rk skip` is built by `rabinKarpNew`: `RabinKarp.new needles = some rk` and `skip = Skip.new rk`.
  `find` calls `rk.findAtSkip s hay span.start stop` (`skip = some s`) or `rk.findAt hay span.start stop` with
  `stop = min span.end hay.size`, and returns `⟨m.start, m.stop⟩`. No `hsz` and no dependence on PR-17.
- Run first (rule 3): `prefilterContracts` in `Tests/AutomataPrefilter.lean` (P13.13, in the suite since session 173) runs the printed right-hand side (`FindExactRhs`, the text after the `↔`, with `OccursIn` as printed) against `c.find hay span = some sp` for every `sp` in a box, through `Choice.new`; its filter `choiceKind c != ctor` is the `hb` of the statement below. Session 173, 300 sets of 2 to 5 needles of 1 to 4 bytes over `a` to `c` (the
  table exists) and 30 sets of 65 to 70 needles (no table: `Skip.new` refuses more than 64), 0 mismatches:
  `contracts/rabinKarp`: `find_exact` 657,280 comparisons (1,744 with the right side true), 0 mismatches; `find_sound_skip` 3,485 comparisons (225,827 vacuous), 0 mismatches; `contracts/rabinKarp-noskip`: `find_exact` 169,760 comparisons (362 with the right side true), 0 mismatches; `find_sound_skip` 10,492 comparisons (1,136,084 vacuous), 0 mismatches.
- Statement, exactly (same file, after P13.23's):
  ```lean
  theorem Choice.find_rabinKarp_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (rk : AhoCorasick.Packed.RabinKarp)
      (skip : Option AhoCorasick.Packed.RabinKarp.Skip) (hb : c = .rabinKarp rk skip)
      (hay : ByteArray) (span sp : Span) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry
  ```
- How:
  1. What `Choice.new` says when it returns `.rabinKarp rk skip`: `RabinKarp.new needles = some rk` and
     `skip = RabinKarp.Skip.new rk` (unfold `rabinKarpNew`, `Option.map`); the other alternatives give other
     constructors (P13.22 step 1). `needles` is the `pats` of `findAt_spec`.
  2. `findAtSkip_eq` rewrites the skip branch to `findAt` (`Skip.new rk = some s`), so both branches are
     `rk.findAt hay span.start (min span.end hay.size)`.
  3. `findAt_spec` gives `IsLeftmostFirst needles hay span.start (min (min span.end hay.size) hay.size) m`; the
     inner `min` is `min span.end hay.size` again (`Nat.min_assoc`, `Nat.min_self`, or `omega`).
  4. `IsLeftmostFirst` has six fields (`id_lt`, `start_ge`, `stop_eq`, `occurs`, `leftmost`, `first`) and the
     right-hand side has six conjuncts, in matching order: `Occurs pats[id]! hay p stop` is
     `OccursIn pats[id]! hay span p` once `span.start ≤ p` is known (`OccursIn` adds `span.start ≤ p` and states
     `stop` as `min span.end hay.size`), `leftmost` (quantified over `p ≥ pos`) gives the "no earlier start" conjunct
     (a `p < span.start` is excluded by `OccursIn` itself), and `first` is the last conjunct as it stands.
  5. Forward: `find = some sp` means `findAt = some m` with `sp = ⟨m.start, m.stop⟩`; `(findAt_spec ..).1` gives
     `IsLeftmostFirst`, then step 4. Backward: build `m := ⟨id, sp.start, sp.end⟩` (the fields of
     `AhoCorasick.Packed.Match`; read the structure first), prove `IsLeftmostFirst` from the six conjuncts, and
     `(findAt_spec ..).2` gives `findAt = some m`. `IsLeftmostFirst.unique` (P13.4) is there if a direction needs it.
- Done when: `Choice.find_rabinKarp_exact` is proved as printed, with its axiom guard; the four commands pass;
  nothing under `Leangrep/` changes. If step 4 does not fit a session, split (rule 7) at step 3.

### P13.25 `[x]` `.memmem`: `find` is the exact span, relative to the Two-Way hypothesis
- Depends on: P13.13.
- `.memmem finder` runs `finder.find hay span.start span.end`, Two-Way with the packed-pair prefilter, whose
  correctness is not proved (PLAN.md "What the phase does not plan"). `memmem.findNaive` is its oracle and is a
  plain total search. The statement takes the agreement as the hypothesis `hTW`, for the one finder, for every
  haystack and every `start` and `stop`; no `hsz` is needed (`findNaive` has no `USize`). `hTW` is **run**: the suite
  compares `Finder.find` and `findNaive` on every memmem finder it builds (session 173: 94,648 comparisons, 0
  mismatches), so a counterexample to Two-Way would be found by the oracle suites, not by this proof.
- Run first (rule 3): `prefilterContracts` in `Tests/AutomataPrefilter.lean` (P13.13, in the suite since session 173) runs the printed right-hand side (`FindExactRhs`, the text after the `↔`, with `OccursIn` as printed) against `c.find hay span = some sp` for every `sp` in a box, through `Choice.new`; its filter `choiceKind c != ctor` is the `hb` of the statement below. Session 173, 300 sets of one needle of 2 to 4 bytes over `a`, `b`, 0 mismatches:
  `contracts/memmem`: `find_exact` 652,560 comparisons (888 with the right side true), 0 mismatches; `find_sound_skip` 1,236 comparisons (64,020 vacuous), 0 mismatches; Two-Way hypothesis (`Finder.find = findNaive`) 94,648 comparisons, 0 mismatches.
- Statement, exactly (same file, after P13.24's):
  ```lean
  theorem Choice.find_memmem_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (finder : Memchr.memmem.Finder)
      (hb : c = .memmem finder)
      (hTW : ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
      (hay : ByteArray) (span sp : Span) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry
  ```
- How:
  1. `findNaive`'s loop `go` is reachable from the proof library although `matchesAt` is `private`: `rfl` sees
     through it. These two compiled in session 173 (`import LeangrepProofs`, `open Leangrep.Memchr`; scratch
     `Naive.lean` in the evidence directory):
     ```lean
     theorem go_succ (hay needle : ByteArray) (last k : Nat) :
         memmem.findNaive.go hay needle last (k + 1) =
           (if (needle.size.all fun j _ => hay[last + 1 - (k + 1) + j]! == needle[j]!) = true
             then some (last + 1 - (k + 1)) else memmem.findNaive.go hay needle last k) := by
       rfl

     theorem go_zero (hay needle : ByteArray) (last : Nat) :
         memmem.findNaive.go hay needle last 0 = none := rfl
     ```
     No port change is needed (do not remove `private`).
  2. `go hay needle last k` tries `i = last + 1 - k, ..., last` in that order: by induction on `k` (with `k ≤ last + 1`)
     it is `some i` exactly when `last + 1 - k ≤ i ≤ last`, the needle occurs at `i`, and it occurs at no `j` in
     `[last + 1 - k, i)`. `nat_all_eq_true` (P13.2) turns the `all` into a `∀`.
  3. `findNaive` itself: `Memchr.clamp` gives `stop' = min stop hay.size`, `start' = min start stop'`; if
     `stop' - start' < needle.size` the result is `none`, else it is `go (last + 1 - start')` with `last = stop' - needle.size`.
     So `findNaive hay needle start stop = some i` exactly when `start' ≤ i`, `i + needle.size ≤ stop'`, the
     needle occurs at `i`, and not earlier from `start'`. Helper `findNaive_eq_some_iff` (state it yourself).
  4. `Choice.new` returning `.memmem finder`: `needles.size = 1` and `finder = Finder.new needles[0]!`, so
     `finder.needle = needles[0]!` by `rfl`, and `needles[0]!` is not empty (the first test of `Choice.new`).
  5. Rewrite `find` with `hTW`, then `findNaive_eq_some_iff` with `start = span.start`, `stop = span.end`: `OccursIn`
     is the same condition (`span.start ≤ p` where `start' = min start stop'`: when `start > stop'` the search is
     empty on both sides, since the needle has at least one byte). The id is 0.
- Done when: `Choice.find_memmem_exact` is proved as printed, with its axiom guard; the four commands pass; nothing
  under `Leangrep/` changes.

### P13.26 `[x]` `Choice.find_exact`: the assembled theorem (Q-27 answered yes, option A: A-26)
- Depends on: P13.13, P13.22, P13.23, P13.24, P13.25. The user's answer to Q-27 (DECISIONS.md PR-17) came in session 195:
  yes, option A, with `hTW` in the form printed here (for every haystack, `start` and `stop`). The statement below is
  PR-17's amended `find_exact`: P13.13's printed text plus the two hypotheses `hsz` and `hTW`.
- `find_exact` for every `Choice` is one `cases c` over the five constructor theorems. `hsz` is used by `.memchr`,
  `.memchr2`, `.memchr3`; `hTW` only by `.memmem`; `.byteSet` and `.rabinKarp` use neither. `hTW` is stated for
  every finder `c` could hold, so it is vacuous for the other constructors.
- Run first (rule 3): the seven `contracts/*` lines of `prefilterContracts` (P13.13) are the run of this statement
  with `hsz` (true of every array) and `hTW` (run by `contracts/memmem`, 94,648 comparisons, 0 mismatches), 0
  mismatches in all, per constructor: `contracts/memchr`: `find_exact` 653,120 comparisons (1,788 with the right side true), 0 mismatches; `find_sound_skip` 2,333 comparisons (62,979 vacuous), 0 mismatches; `contracts/memchr2`: `find_exact` 641,600 comparisons (2,590 with the right side true), 0 mismatches; `find_sound_skip` 4,599 comparisons (123,721 vacuous), 0 mismatches; `contracts/memchr3`: `find_exact` 653,440 comparisons (3,230 with the right side true), 0 mismatches; `find_sound_skip` 7,079 comparisons (188,953 vacuous), 0 mismatches; `contracts/memmem`: `find_exact` 652,560 comparisons (888 with the right side true), 0 mismatches; `find_sound_skip` 1,236 comparisons (64,020 vacuous), 0 mismatches;
  `contracts/byteSet`: `find_exact` 655,280 comparisons (3,847 with the right side true), 0 mismatches; `find_sound_skip` 13,581 comparisons (353,411 vacuous), 0 mismatches; `contracts/rabinKarp`: `find_exact` 657,280 comparisons (1,744 with the right side true), 0 mismatches; `find_sound_skip` 3,485 comparisons (225,827 vacuous), 0 mismatches; `contracts/rabinKarp-noskip`: `find_exact` 169,760 comparisons (362 with the right side true), 0 mismatches; `find_sound_skip` 10,492 comparisons (1,136,084 vacuous), 0 mismatches.
- Statement, exactly (same file, after P13.25's; it replaced P13.13's printed `find_exact`, which now shows this text):
  ```lean
  theorem Choice.find_exact (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
      c.find hay span = some sp ↔
        ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span sp.start ∧
          sp.end = sp.start + needles[id]!.size ∧
          (∀ p id', p < sp.start → id' < needles.size → ¬ OccursIn needles[id']! hay span p) ∧
          (∀ id', id' < id → ¬ OccursIn needles[id']! hay span sp.start) := by sorry
  ```
- How: `cases c` (with `hc` in context, so `generalize` or `subst` as needed: `hb := rfl`):
  `.memchr b` is `find_memchr_exact kind needles _ hc b rfl hay span sp hsz`; `.memchr2 ..` and `.memchr3 ..` are P13.22's
  (with `hsz`); `.byteSet set` is P13.23's; `.rabinKarp rk skip` is P13.24's; `.memmem finder` is P13.25's with
  `hTW finder rfl`. The five statements have the same conclusion text as this one, so each is `exact`.
- Done when: `Choice.find_exact` is proved as printed, with its axiom guard; the four commands pass; nothing under
  `Leangrep/` changes; P13.13's printed `find_exact` is replaced by this text and the note "stay as written until the
  user answers" is removed.

### P13.27 `[x]` `Choice.find_sound_skip`: a candidate is not after the first occurrence (Q-27 answered yes, option A: A-26)
- Depends on: P13.26 (Q-27 was answered yes, PR-17 option A, A-26; the statement below is PR-17's amended `find_sound_skip`).
- What the PikeVM's and the lazy DFA's prefilter need: if any needle occurs at `p` in the span, `find` returns a span
  whose start is at most `p` (so `none` means no needle occurs at all, and a candidate never skips an occurrence). It
  is a corollary of `find_exact`: take the least start `q ≤ p` where some needle occurs, then the least such needle,
  and `find_exact` (backward) says `find` returns exactly that span. No new fact about any `Choice`.
- Run first (rule 3): the `find_sound_skip` halves of the `contracts/*` lines of `prefilterContracts` (P13.13) run this
  statement with `hsz` (true of every array) and `hTW` (run: 94,648 comparisons, 0 mismatches), per constructor,
  comparisons with `OccursIn` true and the conclusion checked, 0 mismatches in all: `memchr` 2,333, `memchr2` 4,599,
  `memchr3` 7,079, `memmem` 1,236, `byteSet` 13,581, `rabinKarp` 3,485, `rabinKarp` without a skip table 10,492.
- Statement, exactly (same file, after `Choice.find_exact`; it replaced P13.13's printed `find_sound_skip` in session 202;
  the note "stay as written until the user answers" is gone):
  ```lean
  theorem Choice.find_sound_skip (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span : Span) (p id : Nat)
      (hid : id < needles.size) (hocc : OccursIn needles[id]! hay span p)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop) :
      ∃ sp, c.find hay span = some sp ∧ sp.start ≤ p := by sorry
  ```
- How:
  1. The least-witness lemma (compiled as printed in session 173, scratch `NatFind.lean`, axioms
     `[propext, Classical.choice, Quot.sound]`). P13.23 adds it to `LeangrepProofs/Basic.lean` (namespace
     `Leangrep.Proofs`); if P13.23 has not run, add it there now:
     ```lean
     /-- Core has no `Nat.find`: a property that holds at `p` has a least witness `q ≤ p`. -/
     theorem exists_least (P : Nat → Prop) : ∀ p, P p → ∃ q, q ≤ p ∧ P q ∧ ∀ r, r < q → ¬ P r := by
       intro p
       induction p using Nat.strongRecOn with
       | _ p ih =>
         intro hp
         by_cases h : ∃ r, r < p ∧ P r
         · obtain ⟨r, hr, hPr⟩ := h
           obtain ⟨q, hq, hPq, hmin⟩ := ih r hr hPr
           exact ⟨q, by omega, hPq, hmin⟩
         · exact ⟨p, Nat.le_refl _, hp, fun r hr hPr => h ⟨r, hr, hPr⟩⟩
     ```
  2. From `hocc` get the least start `q ≤ p` with `∃ id, id < needles.size ∧ OccursIn needles[id]! hay span q`
     (`exists_least` with `P := fun q => ∃ id, id < needles.size ∧ OccursIn needles[id]! hay span q`), then the least
     `id0 ≤ id` with `id0 < needles.size ∧ OccursIn needles[id0]! hay span q` (`exists_least` again, `P` over `id`).
  3. `sp := ⟨q, q + needles[id0]!.size⟩`. `find_exact`'s right-hand side holds for it with `id := id0`: the occurrence
     is step 2; `sp.end` is by `rfl`; "no earlier start" is the minimality of `q` (any `p' < q` with an occurrence
     would contradict it); "no smaller id at `q`" is the minimality of `id0`. So `(find_exact ..).2 ..` gives
     `c.find hay span = some sp`, and `q ≤ p`.
- Done when: `Choice.find_sound_skip` is proved as printed, with its axiom guard; the four commands pass; nothing under
  `Leangrep/` changes; P13.13's printed `find_sound_skip` is replaced by this text.

### P13.28 `[x]` The packed-pair prefilter's candidate is not after the first occurrence (the port change: `Prefilter.find` total)
- Depends on: P13.9 (`memchr_eq_some_iff`, `memchr_eq_none_iff`). Independent of Q-27: the statements carry `hsz` as new
  statements (as P13.9's do).
- `Memchr.memmem.Prefilter.find` (`Leangrep/Memchr.lean`) is the packed-pair scan inside Two-Way: it returns the start of
  the first candidate at or after `pos` whose two rare bytes (`byte1` at `index1` and `byte2` at `index2` of the needle)
  are in place. Rust's contract, and what a proof of Two-Way (or a faster memmem) needs from it: **a candidate is not
  after the first occurrence**. It is `partial`; this task makes it total and proves the statement.
- The port change (rule 7): `Prefilter.find` becomes a total `def` and its inner `go` terminates by `stop - i`. The
  recursion `go (found + 1)` of the original needs `i ≤ found` to decrease, and that comes from
  `memchr_eq_some_iff`, which needs `hay.size < USize.size` (not provable in the port), so the new code carries its
  own termination: the call is `go (max (found + 1) (i + 1))` under a test `i < stop`. Both are no-ops on every
  real input (`memchr` returns `found ≥ i`, and `found < stop`; for `i ≥ stop` the range is empty and `memchr` returns
  `none`): the result is the same function. This is **a change of the body**, not only `termination_by`; printed here
  because it compiled as printed (session 173: a detached worktree at `6743841`, `lake build` 427 jobs, `lake test --
  memchr` 193,546 passed 0 failed, `lake test -- automata-prefilter` 82,320 passed 0 failed, diff in the evidence
  directory as `Prefilter-find-total.patch`). The whole definition, replacing the `partial def` and keeping the doc
  comment as it is today:
  ```lean
  /-- `packedpair::Finder::find_prefilter` on `hay[pos:stop]`: the start of the first candidate
  at or after `pos` whose two rare bytes are in place. -/
  def Prefilter.find (self : Prefilter) (hay : ByteArray) (pos stop : Nat) : Option Nat :=
    let rec go (i : Nat) : Option Nat :=
      if i < stop then
        match memchr self.byte1 hay i stop with
        | none => none
        | some found =>
          let next := max (found + 1) (i + 1)
          if found < pos + self.index1 then go next else
          let aligned1 := found - self.index1
          let aligned2 := aligned1 + self.index2
          if aligned2 < stop && hay[aligned2]! == self.byte2 then some aligned1 else go next
      else none
    termination_by stop - i
    decreasing_by all_goals omega
    go pos
  ```
  Benchmark gate (rule 7; base binary copied before the edit): `one_literal`, `one_literal_word`, `one_miss`,
  `tree_literal`, `tree_word`, `start_literal` (the cases whose literal is a `memmem` prefilter), and the controls
  `one_dense` and `one_every_line`. The loop adds one comparison and one `max` per candidate on top of a `memchr`
  call: expect no change; if a case moves more than 8%, look at the generated C of `Prefilter.find.go` before
  anything else. The binary's sha256 will change (a new definition); record both.
- Run first (rule 3): paste the check below into `Tests/Memchr.lean`, before `def run`, wrapped in
  `section`, `open Leangrep.Memchr.memmem` and `end` (the `open` stays inside the section: outside it `find` is
  ambiguous with `Leangrep.Memchr.memmem.find`), and add `packedPairContracts` as the first line of `run`. A scratch copy
  of `Tests/Memchr.lean` with exactly this paste typechecks (session 173, `TestsMemchrScratch.lean`). See it
  pass **on the unchanged port** (the partial `Prefilter.find`) with `lake test -- memchr`. It runs the statements of
  P13.28 and P13.29 as printed (`PairWF` is `hpf`, `OccAt` is `hocc`, the `Decidable` instances unfold them). Session 173
  (the scratch file `PackedPairSuite.lean`, run with `lake env lean --run`, output `PackedPairSuite.out`):
  `packed-pair: finder-built 600 prefilters, find_le_of_occurs 14910 comparisons (2104682 vacuous), 0 mismatches, 0 violations of the byte and index facts; arbitrary pairs 600 prefilters, 17384 comparisons (2190688 vacuous), 0 mismatches; Pair.new_lt 3000 needles (2980 with a pair, 438 longer than 255), 0 violations` and `3 passed, 0 failed, 0 skipped`.
  ```lean
  /-- `hpf` of `Prefilter.find_le_of_occurs` (P13.28), as printed. -/
  def PairWF (pf : Prefilter) (needle : ByteArray) : Prop :=
    pf.index1 < needle.size ∧ pf.index2 < needle.size ∧ pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]!
  instance (pf : Prefilter) (needle : ByteArray) : Decidable (PairWF pf needle) := by unfold PairWF; infer_instance

  /-- `hocc` of `Prefilter.find_le_of_occurs` (P13.28), as printed. -/
  def OccAt (needle hay : ByteArray) (pos stop p : Nat) : Prop :=
    pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!
  instance (needle hay : ByteArray) (pos stop p : Nat) : Decidable (OccAt needle hay pos stop p) := by
    unfold OccAt; infer_instance

  /-- P13.28: `Prefilter.find_le_of_occurs`, run as printed on `pf` and `needle`: over 4 random haystacks of
  0 to 19 bytes over `a` to `c`, every `pos ≤ stop ≤ hay.size` and every `p ≤ stop + 1`. Returns the
  comparisons made (`hocc` true), the vacuous ones and the mismatches. (`hsz` holds of every array.) -/
  def pairFindRun (g : Rng) (needle : ByteArray) (pf : Prefilter) : Rng × Nat × Nat × Nat := Id.run do
    let mut g := g
    let mut n := 0
    let mut vac := 0
    let mut bad := 0
    for _ in [0:4] do
      let (hl, g1) := g.below 20
      g := g1
      let mut hay := ByteArray.empty
      for _ in [0:hl] do
        let (x, g1) := g.below 3
        g := g1
        hay := hay.push (0x61 + x.toUInt8)
      for stop in [0:hay.size + 1] do
        for pos in [0:stop + 1] do
          for p in [0:stop + 2] do
            if decide (OccAt needle hay pos stop p) then
              n := n + 1
              match pf.find hay pos stop with
              | some k => if !(pos ≤ k && k ≤ p) then bad := bad + 1
              | none => bad := bad + 1
            else vac := vac + 1
    return (g, n, vac, bad)

  /-- P13.28 and P13.29: `find_le_of_occurs` on the prefilters `Finder.new` builds (`Finder.new_find_le_of_occurs`)
  and on arbitrary pairs of positions of the needle (`Prefilter.find_le_of_occurs`), with `PairWF` checked
  on each; `Pair.new_lt` on random needles of 0 to 300 bytes. -/
  def packedPairContracts : TestM Unit := do
    let mut g : Rng := { state := 0x9AC4ED }
    let mut finderPfs := 0
    let mut finderN := 0
    let mut finderVac := 0
    let mut finderBad := 0
    let mut wfBad := 0
    let mut genPfs := 0
    let mut genN := 0
    let mut genVac := 0
    let mut genBad := 0
    for _ in [0:600] do
      let (len, g1) := g.below 7
      g := g1
      let mut needle := ByteArray.empty
      for _ in [0:len + 2] do
        let (x, g1) := g.below 3
        g := g1
        needle := needle.push (0x61 + x.toUInt8)
      -- the prefilter `Finder.new` builds
      if let { kind := .twoWay _ (some pf), .. } := Finder.new needle then
        finderPfs := finderPfs + 1
        if !decide (PairWF pf needle) then wfBad := wfBad + 1
        let (g1, n, vac, bad) := pairFindRun g needle pf
        g := g1
        finderN := finderN + n; finderVac := finderVac + vac; finderBad := finderBad + bad
      -- any two positions of the needle
      let (i1, g1) := g.below needle.size
      let (i2, g1) := g1.below needle.size
      g := g1
      let pf : Prefilter := { byte1 := needle[i1]!, byte2 := needle[i2]!, index1 := i1, index2 := i2 }
      genPfs := genPfs + 1
      let (g1, n, vac, bad) := pairFindRun g needle pf
      g := g1
      genN := genN + n; genVac := genVac + vac; genBad := genBad + bad
    let mut pn := 0
    let mut pnSome := 0
    let mut pnLong := 0
    let mut pnBad := 0
    for _ in [0:3000] do
      let (len, g1) := g.below 301
      g := g1
      let mut needle := ByteArray.empty
      for _ in [0:len] do
        let (x, g1) := g.below 256
        g := g1
        needle := needle.push x.toUInt8
      pn := pn + 1
      match Pair.new needle with
      | none => if needle.size ≥ 2 then pnBad := pnBad + 1
      | some pair =>
        pnSome := pnSome + 1
        if needle.size > 255 then pnLong := pnLong + 1
        if !(pair.index1 < needle.size && pair.index2 < needle.size) then pnBad := pnBad + 1
    IO.println s!"  packed-pair: finder-built {finderPfs} prefilters, find_le_of_occurs {finderN} comparisons ({finderVac} vacuous), {finderBad} mismatches, {wfBad} violations of the byte and index facts; arbitrary pairs {genPfs} prefilters, {genN} comparisons ({genVac} vacuous), {genBad} mismatches; Pair.new_lt {pn} needles ({pnSome} with a pair, {pnLong} longer than 255), {pnBad} violations"
    check "memchr/packed-pair/finder" (finderBad == 0 && wfBad == 0 && finderN ≥ 10000) s!"{finderBad} mismatches, {wfBad} violations, {finderN} comparisons"
    check "memchr/packed-pair/general" (genBad == 0 && genN ≥ 10000) s!"{genBad} mismatches, {genN} comparisons"
    check "memchr/packed-pair/pair_new_lt" (pnBad == 0 && pnLong ≥ 100) s!"{pnBad} violations, {pnLong} long needles"
  ```
- Statement, exactly (in `LeangrepProofs/Memchr.lean`, in a new `namespace Leangrep.Memchr.memmem` section; it
  elaborates, with `sorry`, against the tree at `6743841` plus P13.13; P13.29 prints the three that complete it):
  ```lean
  theorem Prefilter.find_le_of_occurs (pf : Prefilter) (needle hay : ByteArray) (pos stop p : Nat)
      (hpf : pf.index1 < needle.size ∧ pf.index2 < needle.size ∧
        pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]!)
      (hsz : hay.size < USize.size) (hstop : stop ≤ hay.size)
      (hocc : pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!) :
      ∃ c, pf.find hay pos stop = some c ∧ pos ≤ c ∧ c ≤ p := by sorry
  ```
- How:
  1. `go` by induction on `stop - i`, with the invariant `i ≤ p + pf.index1`: `∃ c, go i = some c ∧ pos ≤ c ∧ c ≤ p`.
     Unfold one step with `rw [Prefilter.find.go]` (the pattern for a definition with `termination_by`; the inner
     function is `Leangrep.Memchr.memmem.Prefilter.find.go`).
  2. The byte at `p + index1` is `byte1` (from `hocc` and `hpf`: `hay[p + index1]! = needle[index1]! = byte1`), it is at
     or after `i` and below `stop ≤ hay.size`, so `memchr_eq_none_iff` rules out `none` and `memchr_eq_some_iff`
     gives `found` with `i ≤ found ≤ p + index1` (`IsFirst`), `hay[found]! = byte1`; then `max (found + 1) (i + 1) =
     found + 1`.
  3. Case `found < pos + index1`: the call is `go (found + 1)` and `found + 1 ≤ p + index1` (as `pos ≤ p`), so the
     invariant holds. Case `found ≥ pos + index1`: `aligned1 = found - index1 ≥ pos` and `≤ p`; if the test
     `aligned2 < stop && hay[aligned2]! == byte2` holds the result is `aligned1`, done. If it fails, then
     `found < p + index1` (at `found = p + index1`, `aligned1 = p`, `aligned2 = p + index2 < stop` since
     `index2 < needle.size` and `p + needle.size ≤ stop`, and `hay[p + index2]! = byte2`, so the test would hold):
     recurse as above.
  4. The entry is `go pos` with `pos ≤ p`.
- Done when: `Prefilter.find_le_of_occurs` is proved as printed, with its axiom guard; `Prefilter.find` is total and
  `partial` is gone from its definition (`grep -n 'partial def Prefilter.find' Leangrep/Memchr.lean` finds nothing); the
  check is in suite `memchr` and passes before and after the port change (3 checks more); the four commands pass;
  the benchmark gate holds, with both runs recorded in PROGRESS.md.

### P13.29 `[x]` The packed-pair's pair and its prefilter are well formed; the assembled soundness
- Depends on: P13.28.
- `find_le_of_occurs` (P13.28) takes `hpf`: the two indices are inside the needle and the two bytes are the needle's
  at those indices. `Finder.new` builds its prefilter from `Pair.new needle` (`Pair.new` finds the two rarest bytes in
  the first 255) and `Prefilter.fallback`. This task proves that the built prefilter satisfies `hpf`, and so the
  statement of P13.28 for every prefilter `Finder.new` builds. The proofs are about `Pair.new`'s loop; see step 1.
- Run first (rule 3): the check printed in P13.28 already runs all three statements (`PairWF` on every finder-built prefilter,
  0 violations in 600; `Pair.new_lt` on 3,000 random needles of 0 to 300 bytes, 438 of them longer than 255, 0 violations;
  `find_le_of_occurs` on the finder-built prefilters, 14,910 comparisons, 0 mismatches).
- Statements, exactly (same file, after `Prefilter.find_le_of_occurs`):
  ```lean
  theorem Pair.new_lt (needle : ByteArray) (pair : Pair) (h : Pair.new needle = some pair) :
      pair.index1 < needle.size ∧ pair.index2 < needle.size := by sorry

  theorem Prefilter.fallback_wf (pair : Pair) (needle : ByteArray) (pf : Prefilter)
      (h : Prefilter.fallback pair needle = some pf)
      (h1 : pair.index1 < needle.size) (h2 : pair.index2 < needle.size) :
      pf.index1 < needle.size ∧ pf.index2 < needle.size ∧
        pf.byte1 = needle[pf.index1]! ∧ pf.byte2 = needle[pf.index2]! := by sorry

  theorem Finder.new_find_le_of_occurs (needle : ByteArray) (tw : TwoWay) (pf : Prefilter)
      (hk : (Finder.new needle).kind = .twoWay tw (some pf)) (hay : ByteArray) (pos stop p : Nat)
      (hsz : hay.size < USize.size) (hstop : stop ≤ hay.size)
      (hocc : pos ≤ p ∧ p + needle.size ≤ stop ∧ ∀ j, j < needle.size → hay[p + j]! = needle[j]!) :
      ∃ c, pf.find hay pos stop = some c ∧ pos ≤ c ∧ c ≤ p := by sorry
  ```
- How:
  1. `Pair.new_lt`. `Pair.new` is an `Id.run do` with one `if`, a swap, a `for i in [2:min needle.size 255]` loop over
     four mutable variables and a final `return some ⟨index1, index2⟩`. The proof pattern "a `for` loop that only
     updates variables is a fold" does **not** apply as is: after `unfold Pair.new` and `simp only
     [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure_comp] at h` (session 173, scratch
     `PairNew.lean`) the goal is `forIn (List.range' 2 n) init (fun i s => if .. then pure (yield ..) else ..)`
     inside `Id`, with the `if` outside the `pure`, and `List.forIn_pure_yield_eq_foldl` does not fire. Prove the
     invariant by induction on the list, as `forIn_return_find` does (Proof patterns): for `l : List Nat` with every
     element below `needle.size`, `forIn l s body` returns a state whose two index fields are `< needle.size` when
     `s`'s are (`split` on each `if` of the body; the new index is the loop variable `i`, which is in `l`).
  2. `Prefilter.fallback_wf`: unfold `Prefilter.fallback`; the `if` is the rank test; `byte1 := needle[pair.index1]!`
     and `byte2 := needle[pair.index2]!` by definition.
  3. `Finder.new_find_le_of_occurs`: `hk` says `Finder.new needle` has kind `.twoWay tw (some pf)`; `Finder.new`'s kind is
     an `if` on `needle.size` (the `.twoWay` branch is the third), and its prefilter is
     `(Pair.new needle).bind (Prefilter.fallback · needle)`, so `Pair.new needle = some pair` and
     `Prefilter.fallback pair needle = some pf` (`Option.bind_eq_some_iff`). Then steps 1 and 2 give `hpf`, and
     `Prefilter.find_le_of_occurs` is the conclusion.
- Done when: `Pair.new_lt`, `Prefilter.fallback_wf` and `Finder.new_find_le_of_occurs` are proved as printed, the third
  with its axiom guard; the four commands pass; nothing under `Leangrep/` changes. If step 1 does not fit a session,
  split (rule 7): P13.29a `Pair.new_lt`, P13.29b the other two.

### P13.14 `[x]` `meta`'s dispatch and fallback: the first theorem, and the tasks after it
- Depends on: P13.2.
- PR-14 candidate 4. `Meta.Core.search` (`Leangrep/RegexAutomata/Meta/Strategy.lean`) tries the
  lazy DFA and, when it quits or gives up, runs the PikeVM on the original input and the cache
  the lazy DFA left. The theorem: whatever the lazy DFA does, the result is the PikeVM's
  (leftmost-first, D-022), and the cache stays valid. It is relative to two facts that stay
  tested and are not proved (the lazy DFA agrees with the PikeVM when it answers; the PikeVM's
  answer is the same on every valid cache), packed in `Hyp`. Cache validity must be explicit:
  on a cache that is not the regex's the PikeVM panics (session 158).
- This statement elaborates; its conclusion is what `automata-meta`'s 1,642 fixed-seed
  comparisons check (`open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta`):
  ```lean
  /-- What the wiring theorem is relative to, for a set `Valid` of caches (those `createCache` of this
  regex makes and its searches leave). Not proved today: the oracle suites check `agrees`. -/
  structure Hyp (core : Core) (Valid : Cache → Prop) : Prop where
    create : Valid core.createCache
    hybrid_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
      Valid ((Core.withHybrid (h.trySearch input)).run c).2
    nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchNofail input).run c).2
    /-- When the lazy DFA answers, it answers as the PikeVM does. -/
    agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option Match), core.hybrid = some h →
      Valid c → ((Core.withHybrid (h.trySearch input)).run c).1 = .ok m →
      ((core.searchNofail input).run c).1 = m
    /-- The PikeVM's answer does not depend on which valid cache it runs on (reuse across searches). -/
    independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
      ((core.searchNofail input).run c).1 = ((core.searchNofail input).run c').1

  /-- `search` returns the PikeVM's leftmost-first match whatever the lazy DFA does (it answers,
  quits or gives up), and leaves a valid cache. -/
  theorem Core.search_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : Hyp core Valid)
      (input : Input) (c : Cache) (hc : Valid c) :
      ((core.search input).run c).1 = ((core.searchNofail input).run c).1 ∧
        Valid ((core.search input).run c).2 := by sorry
  ```
- Do: (1) prove `Core.search_eq_nofail` in `LeangrepProofs/RegexAutomata/Meta/Strategy.lean`.
  `Core.search` is a `do` block in `StateM Cache` with one `match`: unfold it
  (`simp only [Core.search, bind, StateT.bind, StateT.run, ...]`), case on `core.hybrid`, then
  on the result of `withHybrid (h.trySearch input)`: `.ok m` closes by `hyp.agrees`, `.error _`
  by `hyp.independent` between the cache before and the cache `withHybrid` left
  (`hyp.hybrid_keeps`). (2) Write the tasks for `searchHalf` and `isMatch` (the forward lazy DFA
  alone: `Hyp` needs the same fields for `Hybrid.Regex.onForward (h.forward.trySearchFwd input)`)
  and `searchSlots` (four outcomes; the capture search on the match's span), and one task for
  the scan loop: `Hybrid.Search.scanFwd` (pure, `partial`) made total, and a version with
  `USize` indices and inlined lookups proved equal to it (`scanFwd` with the two lookups it
  calls is 37 to 55% of the lazy DFA cases, session 158; measure a prototype first, as P13.6's
  history shows the form matters).
- Done when: `Core.search_eq_nofail` is proved as printed, with its guard; the following tasks
  are written here, their statements elaborated.

### P13.30 `[x]` `searchHalf` and `isMatch`: the forward lazy DFA alone
- Depends on: P13.14 (the file `LeangrepProofs/RegexAutomata/Meta/Strategy.lean`, which holds `Hyp` and
  `Core.search_eq_nofail`, and `coreCases` in `Tests/AutomataMeta.lean`, which P13.14 adds).
- `Core.searchHalf` and `Core.isMatch` (`Leangrep/RegexAutomata/Meta/Strategy.lean`) do not run the whole lazy DFA
  (the forward scan, then the reverse scan for the start): a half match or a Boolean needs the end of the match only,
  so they run its forward half, `Hybrid.Regex.onForward (h.forward.trySearchFwd input)`. On a quit or a give-up they run
  the PikeVM on the original input and the cache the lazy DFA left: `searchHalfNofail` (the PikeVM's match as a half
  match) and `isMatchNofail` (`PikeVM.isMatch`, a search of its own: it does not go through `searchNofail`). These are the
  two a candidate-line search and a shortest-match query call (`searchHalf`: `findCandidateLineWindow` and `shortestMatch`,
  PR-14 candidate 4; `isMatch` is the Boolean). The theorems are
  P13.14's, with each field of `Hyp` restated for the forward search: `HypHalf` for `searchHalf`, `HypIsMatch` for
  `isMatch` (two structures, not one, so that each statement reads alone). The two facts the proofs do not prove, `agrees`
  and `independent`, stay tested.
- Statements and proofs. **They compiled as printed** (session 180, against the tree at `003b7de` with P13.14's file;
  evidence `plan/T1.lean` in `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.14/`; the proofs are P13.14's with
  the names changed), and the axiom guard of each theorem printed `[propext, Classical.choice, Quot.sound]`. Paste the
  block into `Strategy.lean` after `Core.search_eq_nofail`'s guard, inside its namespace and `open`s, then the guards below it:
  ```lean
  /-- What `Core.searchHalf_eq_nofail` is relative to: `Hyp`'s facts for the forward lazy DFA alone
  (`Core.searchHalf` runs `h.forward.trySearchFwd` on the forward half of the lazy DFA's cache) and the
  PikeVM's half search. Not proved today: the oracle suites check `agrees`. -/
  structure HypHalf (core : Core) (Valid : Cache → Prop) : Prop where
    create : Valid core.createCache
    fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
      Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
    nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchHalfNofail input).run c).2
    /-- When the forward lazy DFA answers, it answers as the PikeVM's half search does. -/
    agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
      Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
      ((core.searchHalfNofail input).run c).1 = m
    independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
      ((core.searchHalfNofail input).run c).1 = ((core.searchHalfNofail input).run c').1

  /-- `searchHalf` returns the PikeVM's half match whatever the forward lazy DFA does, and leaves a valid cache. -/
  theorem Core.searchHalf_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypHalf core Valid)
      (input : Input) (c : Cache) (hc : Valid c) :
      ((core.searchHalf input).run c).1 = ((core.searchHalfNofail input).run c).1 ∧
        Valid ((core.searchHalf input).run c).2 := by
    unfold Core.searchHalf
    cases hh : core.hybrid with
    | none =>
      simp only []
      simpa using hyp.nofail_keeps input c hc
    | some h =>
      simp only []
      rw [StateT.run_bind]
      have hk := hyp.fwd_keeps h input c hh hc
      generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
      obtain ⟨r, c1⟩ := w
      cases r with
      | ok m =>
        have := hyp.agrees h input c m hh hc (by rw [hw])
        simpa using ⟨this.symm, hk⟩
      | error e =>
        have hk : Valid c1 := hk
        simp only [bind]
        exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩

  /-- What `Core.isMatch_eq_nofail` is relative to: as `HypHalf`, for the Boolean `is_match`. -/
  structure HypIsMatch (core : Core) (Valid : Cache → Prop) : Prop where
    create : Valid core.createCache
    fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
      Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
    nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.isMatchNofail input).run c).2
    /-- When the forward lazy DFA answers, a match exists exactly when the PikeVM's `is_match` says so. -/
    agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
      Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
      ((core.isMatchNofail input).run c).1 = m.isSome
    independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
      ((core.isMatchNofail input).run c).1 = ((core.isMatchNofail input).run c').1

  /-- `isMatch` returns the PikeVM's answer whatever the forward lazy DFA does, and leaves a valid cache. -/
  theorem Core.isMatch_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypIsMatch core Valid)
      (input : Input) (c : Cache) (hc : Valid c) :
      ((core.isMatch input).run c).1 = ((core.isMatchNofail input).run c).1 ∧
        Valid ((core.isMatch input).run c).2 := by
    unfold Core.isMatch
    cases hh : core.hybrid with
    | none =>
      simp only []
      simpa using hyp.nofail_keeps input c hc
    | some h =>
      simp only []
      rw [StateT.run_bind]
      have hk := hyp.fwd_keeps h input c hh hc
      generalize hw : (Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c = w at hk
      obtain ⟨r, c1⟩ := w
      cases r with
      | ok m =>
        have := hyp.agrees h input c m hh hc (by rw [hw])
        simpa using ⟨this.symm, hk⟩
      | error e =>
        have hk : Valid c1 := hk
        simp only [bind]
        exact ⟨hyp.independent input c1 c hk hc, hyp.nofail_keeps input c1 hk⟩
  ```
  ```lean
  /-- info: 'Leangrep.RegexAutomata.Meta.Core.searchHalf_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Core.searchHalf_eq_nofail

  /-- info: 'Leangrep.RegexAutomata.Meta.Core.isMatch_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Core.isMatch_eq_nofail
  ```
- Run first (rule 3): paste the block below into `Tests/AutomataMeta.lean`, before `def run`, and add
  `halfAndIsMatchEqNofail` to `run` after `searchEqNofail`. It uses `coreCases` (P13.14) and runs the statements'
  conclusions, `agrees` and `independent` on the very functions. It typechecks and passes as printed (session 180,
  in place of the file after P13.14's edit). See it pass before proving: `lake test -- automata-meta` prints
  `[searchHalf, isMatch = Nofail] 300 cores of 152 tries, 3000 comparisons each (2170 with a match), 1875 where the forward lazy DFA answered, 1125 where it gave up or quit (854 of them with a match)`
  and `automata-meta: 663 passed, 0 failed, 0 skipped` (655 after P13.14, plus 8 checks).
  ```lean
  /-- PLAN.md P13.30 (run first): the conclusions of `Core.searchHalf_eq_nofail` and `Core.isMatch_eq_nofail` on the
  very functions, for the caches of `coreCases`; and the facts of `HypHalf` and `HypIsMatch` that the oracle suites
  keep testing: `agrees` (when the forward lazy DFA answers `.ok m`, `m` is the PikeVM's half match, and `m.isSome`
  is its `is_match`) and `independent` (the answer on the cache the search left, and on a new cache, is the answer
  on `c`). -/
  def halfAndIsMatchEqNofail : TestM Unit := do
    let (cases, tries) := coreCases 0x13301330 150
    let mut halfComps := 0
    let mut isMatchComps := 0
    let mut answered := 0
    let mut fellBack := 0
    let mut halfMatched := 0
    let mut fellAndMatched := 0
    let mut diffs := 0
    for cs in cases do
      for (cn, c) in cs.caches do
        for input in cs.inputs do
          let ctx := s!"{cs.pats} on {repr cs.hay.data} {repr input.span}, cache {cn}"
          let (r, c1) := (cs.core.searchHalf input).run c
          let (n, _) := (cs.core.searchHalfNofail input).run c
          halfComps := halfComps + 1
          if n.isSome then halfMatched := halfMatched + 1
          if r != n then
            diffs := diffs + 1
            fail "automata-meta/search_half_eq_nofail" s!"{ctx}: searchHalf {repr r}, searchHalfNofail {repr n}"
          let (n1, _) := (cs.core.searchHalfNofail input).run c1
          let (n0, _) := (cs.core.searchHalfNofail input).run cs.re.createCache
          if n1 != n || n0 != n then
            diffs := diffs + 1
            fail "automata-meta/search_half_eq_nofail/independent" ctx
          let (i, ci) := (cs.core.isMatch input).run c
          let (ni, _) := (cs.core.isMatchNofail input).run c
          isMatchComps := isMatchComps + 1
          if i != ni then
            diffs := diffs + 1
            fail "automata-meta/is_match_eq_nofail" s!"{ctx}: isMatch {i}, isMatchNofail {ni}"
          let (ni1, _) := (cs.core.isMatchNofail input).run ci
          let (ni0, _) := (cs.core.isMatchNofail input).run cs.re.createCache
          if ni1 != ni || ni0 != ni then
            diffs := diffs + 1
            fail "automata-meta/is_match_eq_nofail/independent" ctx
          match (Core.withHybrid (Leangrep.RegexAutomata.Hybrid.Regex.onForward (cs.h.forward.trySearchFwd input))).run c with
          | (.ok m, _) =>
            answered := answered + 1
            if m != n || ni != m.isSome then
              diffs := diffs + 1
              fail "automata-meta/half_eq_nofail/agrees" s!"{ctx}: forward lazy DFA {repr m}, PikeVM {repr n}, is_match {ni}"
          | (.error _, _) =>
            fellBack := fellBack + 1
            if n.isSome then fellAndMatched := fellAndMatched + 1
    IO.println s!"  [searchHalf, isMatch = Nofail] {cases.size} cores of {tries} tries, {halfComps} comparisons each ({halfMatched} with a match), {answered} where the forward lazy DFA answered, {fellBack} where it gave up or quit ({fellAndMatched} of them with a match)"
    checkEq "automata-meta/search_half_eq_nofail/differences" diffs 0
    for (k, n, floor) in [("cores", cases.size, 200), ("comparisons", halfComps, 1000), ("matches", halfMatched, 500),
        ("answers of the forward lazy DFA", answered, 300), ("give-ups or quits", fellBack, 300),
        ("give-ups or quits with a match", fellAndMatched, 100)] do
      check s!"automata-meta/search_half_eq_nofail/covers {k}: {n}, at least {floor}" (n ≥ floor)
    checkEq "automata-meta/is_match_eq_nofail/comparisons" isMatchComps halfComps
  ```
- Do: (1) the check above, and see it pass. (2) Paste the block of statements and proofs into `Strategy.lean`; update the
  module doc comment (`Main theorems`). (3) `lake build`: if a proof fails, the cause is a name that changed since
  session 180 (`Core.searchHalf`, `Core.isMatch`, `Hybrid.Regex.onForward`, `DFA.trySearchFwd`); the proof is
  P13.14's: `unfold`, `cases` on `core.hybrid`, `rw [StateT.run_bind]`, `generalize` the lazy DFA's run, `cases` on its
  result. (4) Add the guards. (5) PORT_MAP.md needs no change (no port code).
- Done when: `Core.searchHalf_eq_nofail` and `Core.isMatch_eq_nofail` are in `Strategy.lean` as printed, each with its
  guard; `lake test -- automata-meta` passes with the line above; the four commands pass; nothing under `Leangrep/`
  changes (the binary's sha256 is unchanged).

### P13.31 `[x]` `searchSlots`: four outcomes, and the capture search on the match's span
- Depends on: P13.14 (`Hyp`, `Core.search_eq_nofail`, `coreCases`). Independent of P13.30, in the same files; run them in
  file order (the counts below assume P13.30 is done: `automata-meta` 663 before, 670 after; run first, they are 655 and
  662).
- `Core.searchSlots` (`Leangrep/RegexAutomata/Meta/Strategy.lean`) is the search the capture group queries use
  (`capturesAt`, `-r`, `--json` submatches: PR-14 candidate 4). It has **four outcomes** after the lazy DFA, in two
  branches. With no room for an explicit group (`slots.size ≤ implicitSlotLen`) it is `search` and the match's two slots
  (`copyMatchToSlots`): the P13.14 theorem decides it. With room for groups it asks the lazy DFA (`trySearchMayfail`) for
  the match only, and: (a) no lazy DFA, or (b) the lazy DFA quit or gave up: the PikeVM's capture search
  (`searchSlotsNofail`) on the original input and the cache the lazy DFA left; (c) the lazy DFA found no match: no
  match, the slots as given; (d) it found `m`: the PikeVM's capture search on a copy of the input whose span is `m`'s
  and which is anchored to `m`'s pattern, whose answer must name a pattern (the `panic!` "should find a match" is
  `unreachable` only if that holds).
- **The statement needs two hypotheses on the slots that a run found** (the P13.14 form without them is false). The
  scratch check `plan/SlotsCheck.lean` (session 180; 120 regex sets, 4 caches and 2 inputs each, up to 8 slot arrays:
  7,208 comparisons of `searchSlots` with `searchSlotsNofail`): with an array of **more slots than the regex has**
  (`slotLen + 1`) 14 of 960 comparisons differ (the PikeVM's rows of slots overlap, so slot 0 stays unset: the patterns
  `foo` and `x` on `afooc[1..5]` with 5 slots give `#[none, some 4, none, none, none]`; Rust's `setup_search` sets the
  row length the same way), and with **stale values in the slots** 260 of 960 (all of the regex's slots, every one
  `some 99`) and 540 of 960 (the implicit slots, every one `some 7`) differ: the plain path writes the match's two
  slots and keeps the rest, as Rust's `copy_match_to_slots` does, and the PikeVM clears every slot it is given. With
  neither, 0 of the 4,328 comparisons differ: 3,352 in the plain branch, 374 after a give-up or quit, 174 after no
  match, 428 after a match. The arrays `Captures.all`, `Captures.matches` and `Captures.empty` make (`slotLen`,
  `2 * patternLen` and 0 slots, all `none`) are good. A `Captures` reused for a second search can hold stale values
  (`searchCapturesWith` passes `caps.slots` as they are): the theorem does not cover it, and the port is not changed (both
  behaviours follow Rust's code as read, `copy_match_to_slots` in `meta/strategy.rs` and `setup_search` and `for_state`
  in `pikevm.rs`, not a run of rg). What the callers read there agrees: with stale slots the pattern and the matched pattern's two
  slots, which are all `Captures.getMatch` reads, differ in 0 of 1,920 comparisons. A theorem for reused captures (the
  pattern and those two slots) is not planned: write it as a follow-up task if the callers come to rely on more. Not a
  decision for the user: a statement's scope, printed here with its evidence.
- Statements. **They compiled as printed, proof included** (session 180; evidence `plan/T2.lean`; the guard printed
  `[propext, Classical.choice, Quot.sound]`). `HypSlots.base` is P13.14's `Hyp` (the plain branch calls `search`); the
  rest restate it for `searchSlotsNofail`. Paste the block after P13.30's (or after `Core.search_eq_nofail`'s guard), then the guard:
  ```lean
  /-- The slot arrays a caller gives `search_slots`: no more slots than the regex has, none of them set
  (`Captures.all` and its kin make them so). With more slots than the regex has, the PikeVM's rows of slots
  overlap (Rust's `setup_search` does the same) and it leaves slot 0 unset; with stale values in them, the plain
  path (`copyMatchToSlots`, as Rust's) keeps the ones outside the match's pattern, which the PikeVM clears. -/
  def Core.GoodSlots (core : Core) (slots : Array (Option Nat)) : Prop :=
    slots.size ≤ core.groupInfo.slotLen ∧ ∀ (i : Nat) (h : i < slots.size), slots[i] = none

  /-- What `Core.searchSlots_eq_nofail` is relative to: `Hyp` (the plain path is `Core.search`) and the facts about
  the capture search. Not proved today: the oracle suites check them. -/
  structure HypSlots (core : Core) (Valid : Cache → Prop) : Prop where
    base : Hyp core Valid
    slots_keeps : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), Valid c →
      Valid ((core.searchSlotsNofail input slots).run c).2
    slots_independent : ∀ (input : Input) (slots : Array (Option Nat)) (c c' : Cache), core.GoodSlots slots →
      Valid c → Valid c' →
      ((core.searchSlotsNofail input slots).run c).1 = ((core.searchSlotsNofail input slots).run c').1
    /-- With room for no explicit group, the PikeVM's answer is the match `search` finds, copied. -/
    plain : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), core.GoodSlots slots → Valid c →
      ¬ core.isCaptureSearchNeeded slots.size = true →
      ((core.searchSlotsNofail input slots).run c).1 =
        match ((core.searchNofail input).run c).1 with
        | none => (none, slots)
        | some m => (some m.pattern, copyMatchToSlots m slots)
    /-- When the lazy DFA finds no match, the PikeVM finds none and leaves the slots as they were. -/
    no_match : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache), core.hybrid = some h →
      core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
      ((Core.withHybrid (h.trySearch input)).run c).1 = .ok none →
      ((core.searchSlotsNofail input slots).run c).1 = (none, slots)
    /-- When the lazy DFA finds `m`, the PikeVM on `m`'s span, anchored to its pattern, gives the answer it gives
    on the whole input, and that answer names a pattern. -/
    span : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache) (m : Match),
      core.hybrid = some h → core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
      ((Core.withHybrid (h.trySearch input)).run c).1 = .ok (some m) →
      ((core.searchSlotsNofail { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots).run c).1 =
          ((core.searchSlotsNofail input slots).run c).1 ∧
        ((core.searchSlotsNofail input slots).run c).1.1.isSome = true

  /-- `searchSlots` returns the PikeVM's pattern and slots whatever the lazy DFA does (it finds a match, finds none,
  quits or gives up), and leaves a valid cache. -/
  theorem Core.searchSlots_eq_nofail (core : Core) (Valid : Cache → Prop) (hyp : HypSlots core Valid)
      (input : Input) (slots : Array (Option Nat)) (hs : core.GoodSlots slots) (c : Cache) (hc : Valid c) :
      ((core.searchSlots input slots).run c).1 = ((core.searchSlotsNofail input slots).run c).1 ∧
        Valid ((core.searchSlots input slots).run c).2 := by
    unfold Core.searchSlots
    by_cases hn : core.isCaptureSearchNeeded slots.size = true
    · have hn' : (!core.isCaptureSearchNeeded slots.size) = false := by simp [hn]
      simp only [hn', Bool.false_eq_true, ite_false]
      rw [StateT.run_bind]
      cases hh : core.hybrid with
      | none =>
        have : core.trySearchMayfail input = pure none := by simp [Core.trySearchMayfail, hh]
        rw [this]
        simpa using hyp.slots_keeps input slots c hc
      | some h =>
        have hk := hyp.base.hybrid_keeps h input c hh hc
        have : core.trySearchMayfail input = (fun r => some r) <$> Core.withHybrid (h.trySearch input) := by
          simp [Core.trySearchMayfail, hh]
        rw [this]
        generalize hw : (Core.withHybrid (h.trySearch input)).run c = w at hk
        obtain ⟨r, c1⟩ := w
        have hr : ((Core.withHybrid (h.trySearch input)).run c).1 = r := by rw [hw]
        rw [StateT.run_map, hw]
        have hk : Valid c1 := hk
        cases r with
        | error e =>
          simp only [Functor.map, bind]
          exact ⟨hyp.slots_independent input slots c1 c hs hk hc, hyp.slots_keeps input slots c1 hk⟩
        | ok o =>
          cases o with
          | none =>
            simp only [Functor.map, bind]
            exact ⟨(hyp.no_match h input slots c hh hs hc hn hr).symm, hk⟩
          | some m =>
            simp only [Functor.map, bind]
            have rb : ∀ {α β : Type} (x : StateM Cache α) (f : α → StateM Cache β) (s : Cache),
                (StateT.bind x f).run s = (f (x.run s).1).run (x.run s).2 := fun _ _ _ => rfl
            rw [rb]
            have hsp := hyp.span h input slots c m hh hs hc hn hr
            have hind := hyp.slots_independent
              { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots c1 c hs hk hc
            have hkeep := hyp.slots_keeps
              { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots c1 hk
            generalize hq : (core.searchSlotsNofail
              { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots).run c1 = q at hind hkeep ⊢
            obtain ⟨p, c2⟩ := q
            have hp : p = ((core.searchSlotsNofail input slots).run c).1 := by
              have := hind; dsimp only at this; rw [this, hsp.1]
            have hsome : p.1.isNone = false := by
              rw [hp]; simpa using hsp.2
            dsimp only
            have hne : ¬ (p.1.isNone = true) := by simp [hsome]
            simp only [hne]
            exact ⟨hp, hkeep⟩
    · have hn' : (!core.isCaptureSearchNeeded slots.size) = true := by simpa using hn
      simp only [hn', ite_true]
      rw [StateT.run_bind]
      have hb := Core.search_eq_nofail core Valid hyp.base input c hc
      generalize hw : (core.search input).run c = w at hb
      obtain ⟨r, c1⟩ := w
      obtain ⟨hb1, hb2⟩ := hb
      have hp := hyp.plain input slots c hs hc hn
      dsimp only at hb1 hb2
      simp only [bind]
      rw [hp, ← hb1]
      cases r <;> exact ⟨rfl, hb2⟩
  ```
  ```lean
  /-- info: 'Leangrep.RegexAutomata.Meta.Core.searchSlots_eq_nofail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Core.searchSlots_eq_nofail
  ```
  The two places the proof is not routine: `Core.searchSlots` has a `panic!` that the `unfold`ed goal shows as
  `panicWithPosWithDecl …`. A `show` that restates the goal with your own `panic!` does not match it (the position
  differs), so the proof does not restate: `simp only [Functor.map, bind]`, then `rw [rb]` with `rb`
  (`(StateT.bind x f).run s = (f (x.run s).1).run (x.run s).2 := fun _ _ _ => rfl`), `generalize` the capture search's
  run, and decide the `if` by `hne` (the answer names a pattern), which is what `HypSlots.span`'s second conjunct is
  for.
- Run first (rule 3): paste the two blocks below into `Tests/AutomataMeta.lean`, before `def run`, and add
  `searchSlotsEqNofail` to `run` after the checks of P13.30 (or after `searchEqNofail`). They typecheck and pass as
  printed (session 180). See them pass before proving: `lake test -- automata-meta` prints
  `[searchSlots = searchSlotsNofail] 300 cores of 150 tries, 13320 comparisons: 10680 without room for groups, and with room: 1232 where the lazy DFA gave up or quit, 314 where it found no match, 1094 where it found one`
  and `automata-meta: 670 passed, 0 failed, 0 skipped` (663 after P13.30, plus 7 checks).
  ```lean
  /-- The slot arrays of `Core.GoodSlots` that the checks of P13.31 use for `core`: none, one, the implicit ones, one
  more (when the regex has them), and all of the regex's, none of them set. -/
  def goodSlotSets (core : Core) : List (String × Array (Option Nat)) :=
    let imp := core.nfa.groupInfo.implicitSlotLen
    let full := core.groupInfo.slotLen
    ([("none", #[]), ("one", Array.replicate 1 none), ("implicit", Array.replicate imp none),
      ("implicit + 1", Array.replicate (imp + 1) none), ("all", Array.replicate full none)].filter
        fun (_, a) => a.size ≤ full)

  /-- PLAN.md P13.31 (run first): the conclusion of `Core.searchSlots_eq_nofail` on the very functions, for the
  caches of `coreCases` and the slot arrays of `goodSlotSets`; and each field of `HypSlots` that has an executable
  form: `plain`, `no_match`, `span` (with its second conjunct) and `slots_independent`, on the branch of
  `searchSlots` each belongs to (`slots.size` against `implicitSlotLen`, then what `trySearch` says). -/
  def searchSlotsEqNofail : TestM Unit := do
    let (cases, tries) := coreCases 0x13321332 150
    let mut comps := 0
    let mut plainN := 0
    let mut errN := 0
    let mut noneN := 0
    let mut someN := 0
    let mut diffs := 0
    for cs in cases do
      for (cn, c) in cs.caches do
        for input in cs.inputs do
          for (sn, slots) in goodSlotSets cs.core do
            let ctx := s!"{cs.pats} on {repr cs.hay.data} {repr input.span}, cache {cn}, slots {sn}"
            let (r, c1) := (cs.core.searchSlots input slots).run c
            let (n, _) := (cs.core.searchSlotsNofail input slots).run c
            comps := comps + 1
            if r != n then
              diffs := diffs + 1
              fail "automata-meta/search_slots_eq_nofail" s!"{ctx}: searchSlots {repr r}, searchSlotsNofail {repr n}"
            -- `slots_independent`
            let (n1, _) := (cs.core.searchSlotsNofail input slots).run c1
            let (n0, _) := (cs.core.searchSlotsNofail input slots).run cs.re.createCache
            if n1 != n || n0 != n then
              diffs := diffs + 1
              fail "automata-meta/search_slots_eq_nofail/independent" ctx
            if !cs.core.isCaptureSearchNeeded slots.size then
              -- `plain`
              plainN := plainN + 1
              let want := match ((cs.core.searchNofail input).run c).1 with
                | none => ((none : Option PatternID), slots)
                | some m => (some m.pattern, Leangrep.RegexAutomata.Meta.copyMatchToSlots m slots)
              if n != want then
                diffs := diffs + 1
                fail "automata-meta/search_slots_eq_nofail/plain" s!"{ctx}: PikeVM {repr n}, copied {repr want}"
            else
              match (Core.withHybrid (cs.h.trySearch input)).run c with
              | (.error _, _) => errN := errN + 1
              | (.ok none, _) =>
                -- `no_match`
                noneN := noneN + 1
                if n != (none, slots) then
                  diffs := diffs + 1
                  fail "automata-meta/search_slots_eq_nofail/no_match" s!"{ctx}: PikeVM {repr n}"
              | (.ok (some m), _) =>
                -- `span`
                someN := someN + 1
                let input' := { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern }
                let (n', _) := (cs.core.searchSlotsNofail input' slots).run c
                if n' != n || n.1.isNone then
                  diffs := diffs + 1
                  fail "automata-meta/search_slots_eq_nofail/span" s!"{ctx}: on the span {repr n'}, on the whole {repr n}"
    IO.println s!"  [searchSlots = searchSlotsNofail] {cases.size} cores of {tries} tries, {comps} comparisons: {plainN} without room for groups, and with room: {errN} where the lazy DFA gave up or quit, {noneN} where it found no match, {someN} where it found one"
    checkEq "automata-meta/search_slots_eq_nofail/differences" diffs 0
    for (k, n, floor) in [("cores", cases.size, 200), ("comparisons", comps, 5000), ("plain", plainN, 2000),
        ("capture searches after a give-up", errN, 200), ("capture searches after no match", noneN, 100),
        ("capture searches after a match", someN, 300)] do
      check s!"automata-meta/search_slots_eq_nofail/covers {k}: {n}, at least {floor}" (n ≥ floor)
  ```
- Do: (1) the check, and see it pass. (2) Paste the statements and proof into `Strategy.lean`; module doc comment. (3) `lake
  build`; (4) the guard. (5) No port code, no PORT_MAP.md change.
- Done when: `Core.searchSlots_eq_nofail` is in `Strategy.lean` as printed with its guard; `lake test -- automata-meta`
  prints the line above; the four commands pass; the binary's sha256 is unchanged.

### P13.32 `[x]` The lazy DFA's scan loop: `scanFwd` total, and the form `fwdLoop` calls, proved equal (the port change)
- Depends on: P13.2 (the library). Independent of P13.14, P13.30 and P13.31: it touches `Hybrid/Search.lean`, the suite
  `Tests/AutomataMetaHybrid.lean` and a new proof module.
- `Hybrid.Search.scanFwd` (`Leangrep/RegexAutomata/Hybrid/Search.lean`, `partial`) follows the lazy DFA's table
  forward while the state is untagged and the transition known: the part of `find_fwd_imp` that needs no write to the
  cache, and the hot loop of every lazy DFA search. It calls `DFA.nextStateUntagged` (the table read) and, through it,
  `ByteClasses.get`, neither inlined. With the two, it is 44.2% of `one_no_literal`'s 1,536 profile samples, 37.0% of
  `tree_no_literal` and 55.3% of `tree_unicode_greek` (session 158; PR-14 candidate 4). The task: make `scanFwd` total
  (`termination_by stop - pos`), add `scanFwdFast`, the same loop with the two lookups written out, prove them equal, and
  make `fwdLoop` call `scanFwdFast`.
- **Measured first** (session 180, outside the repository: a detached worktree at `003b7de` with the variants below
  swapped into `fwdLoop`, binaries built by `lake build leangrep`, `scripts/bench.sh -n 5 -t 300` on the three cases, one
  binary after the other, `uptime` load average about 0.8; best of five, ms of leangrep; every case `ok`; the
  base twice, before and after). The form matters, as P13.6 found: the totality alone changes nothing, and the inlining
  is the whole gain that this measurement shows. The `USize` variant moved `pos`, `stop` and the haystack read
  (`uget`) to `USize` and kept the other two reads (`classes[..]!` and `trans[..]!`) as bounds-checked reads: it was
  not faster than the `Nat` form:

  | binary | `tree_unicode_greek` | `tree_no_literal` | `one_no_literal` |
  |---|---|---|---|
  | base (`003b7de`) | 114, 113 | 167, 168 | 139, 139 |
  | `scanFwd` total, nothing else | 112 | 171 | 140 |
  | + lookups inlined, `Nat` indices (printed below) | 78 | 132 | 105 |
  | + lookups inlined, `USize` `pos`/`stop` and `uget` on the haystack | 77 | 132 | 104 |

  That is 31%, 21% and 25% faster. The `USize` variant is not printed: it is the same speed, and its equality proof would
  need `hay.size < USize.size` and an index below `USize.size` (the proof library has no lemma that gives them for an
  array). A `uget` on `trans` or `classes` would need the table's size to be known, which the port does not have; that
  variant was not tried. (PR-14's text for this candidate says "`USize` indices and inlined lookups": this task prints
  the `Nat` form, on the measurement above; DECISIONS.md A-24 records the difference.) `scanRev` has the same shape
  and is not part of this task; its share of any case was not measured (session 158's profiles name `scanFwd` only).
- The port change (rule 7). It is a new definition and a change of one call, printed here because it compiled as printed
  (session 180: the same worktree, `lake build` 429 jobs; `lake test` 0 failed; `scripts/difftest.sh` 2,793 passed 0
  failed; `scripts/lint.sh` ok; the diff is `scanFwdFast-port.patch` in the evidence directory). Replace the `partial def
  scanFwd` and its doc comment by this:
  ```lean
  /-- Follow the table forward from `pos` while the state is untagged and its transition is
  known: the part of `find_fwd_imp`'s unrolled loop that needs no write to the cache. -/
  def scanFwd (dfa : DFA) (cache : @& Cache) (hay : @& ByteArray) (stop : Nat)
      (pos : Nat) (sid : LazyStateID) : Scan :=
    if pos < stop then
      let nxt := dfa.nextStateUntagged cache sid hay[pos]!
      if nxt.isTagged then { pos, prev := sid, next := nxt, stopped := true }
      else scanFwd dfa cache hay stop (pos + 1) nxt
    else { pos, prev := sid, next := sid, stopped := false }
  termination_by stop - pos
  decreasing_by omega

  /-- `scanFwd` with the two lookups it makes written out: `DFA.nextStateUntagged` is
  `cache.trans[sid.asUsizeUnchecked + (dfa.classes.get byte).toNat]!`, `ByteClasses.get` is
  `classes[byte.toNat]!` and `LazyStateID.isTagged` is `val.toNat > MAX`. It takes the two tables, not the
  `DFA` and the `Cache`, so that the loop's only calls are the three array reads. Equal to `scanFwd`
  (`LeangrepProofs/RegexAutomata/Hybrid/Search.lean`, `scanFwdFast_eq`); the lookups, not inlined, were 37 to
  55% of the lazy DFA's cases (PLAN.md P13.32). -/
  def scanFwdFast (classes : @& ByteArray) (trans : @& Array LazyStateID) (hay : @& ByteArray)
      (stop : Nat) (pos : Nat) (sid : LazyStateID) : Scan :=
    if pos < stop then
      let nxt := trans[sid.val.toNat + (classes[hay[pos]!.toNat]!).toNat]!
      if nxt.val.toNat > LazyStateID.MAX then { pos, prev := sid, next := nxt, stopped := true }
      else scanFwdFast classes trans hay stop (pos + 1) nxt
    else { pos, prev := sid, next := sid, stopped := false }
  termination_by stop - pos
  decreasing_by omega
  ```
  and in `fwdLoop`, replace the line `let scan := scanFwd dfa (← get) hay input.end «at» sid` by
  ```lean
        let cache ← get
        let scan := scanFwdFast dfa.classes.classes cache.trans hay input.end «at» sid
  ```
  (the two lines have the indentation of the line they replace). Do **step 1 first** (the definitions only, `fwdLoop`
  untouched, so the binary does what it did), then the check, then the proof, then the call.
- Run first (rule 3): paste the block into `Tests/AutomataMetaHybrid.lean`, before `def run`, and add `scanFwdChecks` as
  the last line of `run` (after `randomPairs`). It compares `scanFwd` with `scanFwdFast` on the forward lazy DFA of random
  regexes and the cache real searches left (every state the cache holds, every start position, `stop` at the end and at the
  middle). It typechecks and passes as printed (session 180). After step 1, `lake test -- automata-meta` prints
  `[scanFwdFast] 120 regexes of 122 tries, 26904 comparisons (24161 stopped, 12436 of them at an unknown transition, 2743 ran to the end, 970 that followed more than one transition)`
  and the suite gains exactly 7 checks: `automata-meta` 655 before and `662 passed, 0 failed, 0 skipped` after on a
  tree with P13.14 done; with P13.30 done as well it is 663 and 670, with P13.31 too 670 and 677. (Session 180's scratch
  run, on `003b7de` without P13.14's check, went from 648 to 655.)
  ```lean
  /-- PLAN.md P13.32 (run first): `Search.scanFwdFast`, which reads the two tables directly, gives the
  result of `Search.scanFwd`, which calls `DFA.nextStateUntagged` and `ByteClasses.get`: on the forward
  lazy DFA of random regexes and the cache real searches left (so that the table holds known transitions,
  unknown ones and tagged ones), for every state the cache holds, from every position of the haystack,
  with `stop` at the end and at the middle. (Both read out of bounds with a panic, `stop` past the haystack
  or a state past the table, so the check stays within them: a call from `fwdLoop` always does.) -/
  def scanFwdChecks : TestM Unit := do
    let same (a b : Hybrid.Search.Scan) : Bool :=
      a.pos == b.pos && a.prev == b.prev && a.next == b.next && a.stopped == b.stopped
    let mut g : Rng := { state := 0x5CA7F0D }
    let mut sets := 0
    let mut tries := 0
    let mut comps := 0
    let mut stoppedN := 0
    let mut ranOut := 0
    let mut longRuns := 0
    let mut unknownN := 0
    let mut diffs := 0
    while sets < 120 && tries < 5000 do
      tries := tries + 1
      let (np, g1) := g.below 3
      g := g1
      let mut pats := #[]
      for _ in [0:np + 1] do
        let (p, g') := genPattern g
        pats := pats.push p
        g := g'
      let (hay, g') := genHaystack g
      g := g'
      let .ok re := Regex.newMany pats | continue
      let some h := hybridOf re | continue
      let (_, c1) := search re (Input.new hay) re.createCache
      let (_, c2) := isMatch re (Input.new hay) c1
      let some hc := c2.hybrid | continue
      let dfa := h.forward
      let cache := hc.forward
      sets := sets + 1
      let stride := 1 <<< dfa.stride2
      for i in [0:cache.states.size] do
        let sid := Hybrid.LazyStateID.newUnchecked (i * stride)
        for pos in [0:hay.size + 1] do
          for stop in [hay.size, (pos + hay.size) / 2] do
            let a := Hybrid.Search.scanFwd dfa cache hay stop pos sid
            let b := Hybrid.Search.scanFwdFast dfa.classes.classes cache.trans hay stop pos sid
            comps := comps + 1
            if a.stopped then stoppedN := stoppedN + 1 else ranOut := ranOut + 1
            if a.pos > pos + 1 then longRuns := longRuns + 1
            if a.stopped && a.next.isUnknown then unknownN := unknownN + 1
            if !same a b then
              diffs := diffs + 1
              fail "automata-meta/scanFwdFast" s!"{pats} on {repr hay.data}: sid {repr sid} pos {pos} stop {stop}"
    IO.println s!"  [scanFwdFast] {sets} regexes of {tries} tries, {comps} comparisons ({stoppedN} stopped, {unknownN} of them at an unknown transition, {ranOut} ran to the end, {longRuns} that followed more than one transition)"
    checkEq "automata-meta/scanFwdFast/differences" diffs 0
    for (k, n, floor) in [("regexes", sets, 100), ("comparisons", comps, 10000), ("stopped scans", stoppedN, 1000), ("scans stopped at an unknown transition", unknownN, 100),
        ("scans that ran to the end", ranOut, 1000), ("long runs", longRuns, 500)] do
      check s!"automata-meta/scanFwdFast/covers {k}: {n}, at least {floor}" (n ≥ floor)
  ```
- The proof. **It compiled as printed** (session 180; the guard printed `[propext, Classical.choice, Quot.sound]`): a new
  module `LeangrepProofs/RegexAutomata/Hybrid/Search.lean`, with `import LeangrepProofs.RegexAutomata.Hybrid.Search`
  added to `LeangrepProofs.lean` (the file below, whole). The proof is an induction on `stop - pos`; the step is two `rfl`
  facts (`DFA.nextStateUntagged` and `LazyStateID.isTagged` unfold to what `scanFwdFast` writes) and a case split on
  the tag test.
  ```lean
  import Leangrep.RegexAutomata.Hybrid.Search
  import LeangrepProofs.Basic

  /-!
  # Proofs about `Leangrep/RegexAutomata/Hybrid/Search.lean` (PLAN.md P13.32)

  `Search.scanFwd` follows the lazy DFA's table forward while the state is untagged and the transition is
  known; `Search.scanFwdFast` is the same loop with the two lookups it makes (`DFA.nextStateUntagged`,
  `ByteClasses.get`) written out, which is what `fwdLoop` calls. `scanFwdFast_eq` says they are equal.

  Main theorem: `scanFwdFast_eq`. Helper: `scanFwdFast_eq_aux`.
  -/
  namespace Leangrep.RegexAutomata.Hybrid
  open Leangrep.RegexAutomata.Hybrid.Search

  theorem scanFwdFast_eq_aux (dfa : DFA) (cache : Cache) (hay : ByteArray) :
      ∀ (n stop pos : Nat) (sid : LazyStateID), stop - pos = n →
        scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid := by
    intro n
    induction n with
    | zero =>
      intro stop pos sid hn
      rw [scanFwdFast, scanFwd]
      have : ¬ pos < stop := by omega
      simp [this]
    | succ n ih =>
      intro stop pos sid hn
      rw [scanFwdFast, scanFwd]
      have hp : pos < stop := by omega
      simp only [hp, ite_true]
      have key : dfa.nextStateUntagged cache sid hay[pos]! =
          cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! := rfl
      have key2 : (dfa.nextStateUntagged cache sid hay[pos]!).isTagged =
          decide ((dfa.nextStateUntagged cache sid hay[pos]!).val.toNat > LazyStateID.MAX) := rfl
      rw [key2, key]
      generalize cache.trans[sid.val.toNat + (dfa.classes.classes[hay[pos]!.toNat]!).toNat]! = nxt
      by_cases hg : nxt.val.toNat > LazyStateID.MAX
      · simp [hg]
      · simp only [hg, decide_false, Bool.false_eq_true, ite_false]
        exact ih stop (pos + 1) nxt (by omega)

  /-- The loop `fwdLoop` calls, with the two lookups written out, is `scanFwd`. -/
  theorem scanFwdFast_eq (dfa : DFA) (cache : Cache) (hay : ByteArray) (stop pos : Nat) (sid : LazyStateID) :
      scanFwdFast dfa.classes.classes cache.trans hay stop pos sid = scanFwd dfa cache hay stop pos sid :=
    scanFwdFast_eq_aux dfa cache hay _ stop pos sid rfl

  /-- info: 'Leangrep.RegexAutomata.Hybrid.scanFwdFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms scanFwdFast_eq

  end Leangrep.RegexAutomata.Hybrid
  ```
- The module header (CLAUDE.md rule 5): in `Leangrep/RegexAutomata/Hybrid/Search.lean`'s header, after the bullet that
  says `scanFwd` and `scanRev` make one transition per step, add this sentence to it (a comment; the binary does not
  change): "`fwdLoop` calls `scanFwdFast`, the same loop as `scanFwd` with the two lookups it makes
  (`DFA.nextStateUntagged`, `ByteClasses.get`) written out, which is faster; `scanFwd` stays as its specification,
  total, and `LeangrepProofs` proves them equal (P13.32)."
- Benchmark gate (rule 7; copy the binary before the edit and check its sha256 against the one `lake build` made): run
  `scripts/bench.sh -n 5 -t 300` on `one_no_literal`, `tree_no_literal`, `tree_unicode_greek` (the three the loop
  dominates), `tree_unicode_word`, `one_surrounding_words`, `one_only_matching`, `one_unicode_boundary`,
  `start_unicode`, `one_every_line`, `one_dense`, `one_multiline` (the other cases that search through the lazy DFA, and
  the short-search cases that pay its fixed cost; the prefixes also select `one_only_matching_count`,
  `start_unicode_casei` and `one_dense_captures`), base then new, serially. **No case more than 8% slower**, and the
  three first at least 10% faster than the base's best. The printed form, as the gate was run in session 180 (base the
  binary of `003b7de`, sha256 `69fbcfc9972190a19a2e350c1098c44257350a6601bf1df866ffc549abe16e98`; new the binary
  with the three edits above, sha256 `a56458208bf31fca71ba5d1993153f00b6eb0e3d98c6889320bdee6db8c122df`; `uptime`
  `03:37:37 ... load average: 1,24, 1,37, 1,24` before the base and `03:37:51 ... 1,26, 1,37, 1,25` before the new; best of
  five, ms of leangrep, every case `ok` in both):

  | case | base | new | change |
  |---|---|---|---|
  | tree_unicode_greek | 114 | 78 | -31.6% |
  | tree_no_literal | 167 | 132 | -21.0% |
  | one_no_literal | 138 | 103 | -25.4% |
  | tree_unicode_word | 53 | 54 | +1.9% |
  | one_surrounding_words | 34 | 34 | 0% |
  | one_dense | 39 | 39 | 0% |
  | one_every_line | 688 | 703 | +2.2% |
  | one_only_matching | 56 | 55 | -1.8% |
  | one_only_matching_count | 26 | 24 | -7.7% |
  | one_multiline | 23 | 23 | 0% |
  | start_unicode | 58 | 58 | 0% |
  | start_unicode_casei | 58 | 57 | -1.7% |
  | one_dense_captures | 162 | 165 | +1.9% |
  | one_unicode_boundary | 696 | 664 | -4.6% |

  If the three are not 10% faster, stop and report with both tables: either the machine is loaded or `scanFwdFast` is
  not what was measured. If a case is over 8% slower, run the three paired batches of rule 7. Record both runs, `uptime`
  beside each, and both sha256 in PROGRESS.md. The binary's sha256 changes (new definitions).
- Done when: `scanFwd` is a total `def` (no `partial` in its definition); `scanFwdFast_eq` is proved as printed with its
  guard; `fwdLoop` calls `scanFwdFast`; `lake test -- automata-meta` prints the `[scanFwdFast]` line above; the four commands
  pass (`lake build` has one more job for the new module); the benchmark gate holds. PORT_MAP.md: the `hybrid/search.rs`
  row says `scanFwd` is total and `fwdLoop` calls `scanFwdFast`.

### P13.15 `[x]` Glob sets and gitignore precedence: two proofs given, and the tasks after it
- Depends on: P13.5, P13.20.
- PR-14 candidate 5, restated by PR-15 (A-25) after the statements first printed here were run.
  `GlobSet.matchesCandidate` (`Leangrep/Globset.lean`) answers through ten strategies (P12.10a,
  P12.10b, P13.20) and must return exactly the indices of the globs that match, ascending, each
  once. Both production callers read only that list: `Gitignore.matchedStripped` takes the last
  index allowed on this kind of entry, `Types.matched` the last index.
- What changed from the first text of this task:
  - the reference is P13.17's `Matches`, not "one regex per glob". For the strategies that run a
    regex the statement carries the hypothesis `RegexAgrees`, which stays tested;
  - `prefix_spec` and `suffix_spec` are stated from the strategy, not from `Glob.prefix` and
    `Glob.suffix`: both extractors also answer for a glob that is all literals (`a` has the
    prefix `a`), where the claim is false (session 159: 3,936 and 3,590 failures of about
    360,000 keyed on the extractor, 0 keyed on the strategy);
  - a path whose last component is `..` is excluded by `HasName` for Rust's basename and
    extension strategies (`Pathutil.fileName` gives it no name, as Rust's `file_name`; the walk
    never asks about one). P13.20's three strategies need no such hypothesis;
  - `Gitignore.matchedStripped_spec` is proved, and so is the precedence between overrides,
    ignore files and file types: both proofs are printed below.
- The glob half, in `LeangrepProofs/Globset/Glob.lean`. These statements elaborate against the
  tree after P13.20 and were run in session 159 (each strategy's claim: 0 of 705,188 under
  gitignore's options and 806,124 under the defaults on paths with a file name; a set of 771
  globs: 0 of 1,364 paths, five option sets). Exactly:
  ```lean
  /-- The paths the strategies are right about: empty, or with a file name (`Pathutil.fileName`
  gives none to a path whose last component is `..`, as Rust's `file_name`). -/
  def HasName (p : ByteArray) : Prop := p.isEmpty = true ∨ (Pathutil.fileName p).isSome = true

  /-- The link that stays tested, not proved: the glob's regex, run by the regex engine, decides
  `GlobMatches`. (Run: 0 of 25,271,140; and `Matches` against Rust's answers: 0 of 118,456.) -/
  def RegexAgrees (g : Glob) : Prop :=
    ∀ re, newRegex g.re = .ok re → ∀ p : ByteArray, re.isMatch (.new p) = true ↔ GlobMatches g p

  /-- The strategies that run a glob's regex: for these the guarantee rests on `RegexAgrees`. -/
  def UsesRegex : MatchStrategy → Prop
    | .regex | .requiredExtension _ | .component _ => True
    | _ => False

  theorem basenameLiteral_spec (g : Glob) (lit : String) (h : g.basenameLiteral = some lit) (p : ByteArray)
      (hp : HasName p) : GlobMatches g p ↔ (Candidate.fromBytes p).basename = lit.toUTF8 := by sorry

  theorem ext_spec (g : Glob) (ext : String) (h : g.ext = some ext) (p : ByteArray) (hp : HasName p) :
      GlobMatches g p ↔ (Candidate.fromBytes p).ext = ext.toUTF8 := by sorry

  /-- Necessary only: the strategy still runs the glob's regex. -/
  theorem requiredExt_spec (g : Glob) (ext : String) (h : g.requiredExt = some ext) (p : ByteArray) (hp : HasName p) :
      GlobMatches g p → (Candidate.fromBytes p).ext = ext.toUTF8 := by sorry

  /-- **Keyed on the strategy `GlobSet.new` dispatches on, not on `Glob.prefix`.** `Glob.prefix`
  and `Glob.suffix` also answer for a glob that is all literals (`a` gives the prefix `a` and the
  suffix `a`), where the claim is false (path `aa`; run: 3,936 and 3,590 failures keyed on the
  extractor, 0 keyed on the strategy or with `g.literal = none`). It is the order of the cascade in
  `MatchStrategy.new` (the literal strategies first) that makes the two strategies right. -/
  theorem prefix_spec (g : Glob) (pre : String) (h : MatchStrategy.new g = .prefix pre) (p : ByteArray) :
      GlobMatches g p ↔ Strategy.startsWith pre.toUTF8 p = true := by sorry

  theorem suffix_spec (g : Glob) (suf : String) (comp : Bool) (h : MatchStrategy.new g = .suffix suf comp) (p : ByteArray) :
      GlobMatches g p ↔ (Strategy.endsWith suf.toUTF8 p = true ∨ (comp = true ∧ p = (suf.drop 1).toString.toUTF8)) := by sorry

  /-- `GlobSet.new` drops a strategy whose searcher is `none`; `RabinKarp.new` is `none` only for no
  needles or an empty needle, and these never are empty. -/
  theorem prefix_ne_empty (g : Glob) (pre : String) (h : g.prefix = some pre) : pre ≠ "" := by sorry

  theorem suffix_ne_empty (g : Glob) (suf : String) (comp : Bool) (h : g.suffix = some (suf, comp)) : suf ≠ "" := by sorry

  /-- **Primary.** A glob set returns exactly the indices of the globs that match, ascending, each
  once: given that the regex agrees for the globs a regex decides. -/
  theorem GlobSet.matchesCandidate_spec (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
      (p : ByteArray) (hp : HasName p) :
      (∀ i, i ∈ (set.matchesCandidate (Candidate.fromBytes p)).toList ↔ i < globs.size ∧ GlobMatches globs[i]! p) ∧
      (set.matchesCandidate (Candidate.fromBytes p)).toList.Pairwise (· < ·) := by sorry
  ```
- The gitignore half, in two modules, both `namespace Leangrep.Ignore` with
  `open Leangrep.Globset`. They compile as printed, the two proofs included (session 159);
  `matchedStripped_lastRule` is the proof to write. `LeangrepProofs/Ignore/Gitignore.lean`
  (`import Leangrep.Ignore.Gitignore`, `import LeangrepProofs.Basic`), exactly:
  ```lean
  /-- An early-return loop over a list, in the form `do` notation gives it in `Id`: it is a `find?`. -/
  theorem forIn_return_find {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
      (forIn (m := Id) l ((none : Option β), ()) fun x _ =>
          if p x = true then pure (ForInStep.done (some (f x), ())) else pure (ForInStep.yield (none, ()))) =
        pure ((l.find? p).map f, ()) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : p a
      · simp [h]
      · simp [h, ih]

  /-- One file's rules: of the globs that match, the last one allowed on this kind of entry decides. -/
  theorem Gitignore.matchedStripped_spec (gi : Gitignore) (path : String) (isDir : Bool) (hne : !gi.isEmpty) :
      gi.matchedStripped path isDir =
        match ((gi.set.matchesCandidate (.new path)).toList.reverse.find? fun i =>
            !gi.globs[i]!.isOnlyDir || isDir) with
        | none => .none
        | some i => if gi.globs[i]!.isWhitelist then .whitelist gi.globs[i]! else .ignore gi.globs[i]! := by
    have hne' : gi.isEmpty = false := by simpa using hne
    unfold Gitignore.matchedStripped
    simp only [hne', Bool.false_eq_true, ite_false]
    rw [← Array.forIn_toList, Array.toList_reverse]
    have key := forIn_return_find (gi.set.matchesCandidate (Candidate.new path)).toList.reverse
      (fun i => !gi.globs[i]!.isOnlyDir || isDir)
      (fun i => if gi.globs[i]!.isWhitelist = true then Match.whitelist gi.globs[i]! else Match.ignore gi.globs[i]!)
    simp only [key]
    cases List.find? (fun i => !gi.globs[i]!.isOnlyDir || isDir)
        (gi.set.matchesCandidate (Candidate.new path)).toList.reverse <;> rfl

  /-- info: 'Leangrep.Ignore.Gitignore.matchedStripped_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Gitignore.matchedStripped_spec

  /-- gitignore's rule selection, with no glob set in it: of the rules that match (`M i`) and are
  allowed on this kind of entry, the last one decides. -/
  def lastRule (rules : Array Gitignore.Glob) (M : Nat → Bool) (isDir : Bool) : Match Gitignore.Glob :=
    match (List.range rules.size).reverse.find? fun i => M i && (!rules[i]!.isOnlyDir || isDir) with
    | none => .none
    | some i => if rules[i]!.isWhitelist then .whitelist rules[i]! else .ignore rules[i]!

  /-- **Primary.** `matchedStripped` is `lastRule`, for any glob set that returns the matching
  indices in ascending order: nothing else about the glob set is observed. -/
  theorem Gitignore.matchedStripped_lastRule (gi : Gitignore) (path : String) (isDir : Bool) (M : Nat → Bool)
      (hne : gi.isEmpty = false)
      (hmem : ∀ i, i ∈ (gi.set.matchesCandidate (.new path)).toList ↔ i < gi.globs.size ∧ M i = true)
      (hsorted : (gi.set.matchesCandidate (.new path)).toList.Pairwise (· < ·)) :
      gi.matchedStripped path isDir = lastRule gi.globs M isDir := by sorry
  ```
  `LeangrepProofs/Ignore/Dir.lean` (`import Leangrep.Ignore.Dir`), exactly:
  ```lean
  /-- How the three kinds of source combine: an override decides alone; otherwise any "ignore"
  beats any "whitelist", ignore files before file types; of two whitelists the file type's is kept. -/
  def combine (ov ig ty : Match IgnoreMatch) : Match IgnoreMatch :=
    if !ov.isNone then ov
    else if ig.isIgnore then ig
    else if ty.isIgnore then ty
    else if ty.isWhitelist then ty
    else if ig.isWhitelist then ig
    else .none

  theorem Ignore.matched_eq_combine (self : Ignore) (path : String) (isDir : Bool) :
      self.matched path isDir =
        let p := (Pathutil.stripPrefix "./" path).getD path
        combine
          (if self.inner.overrides.isEmpty then .none else (self.inner.overrides.matched p isDir).map IgnoreMatch.override)
          (if self.hasAnyIgnoreRules then self.matchedIgnore p isDir else .none)
          (if self.inner.types.isEmpty then .none else (self.inner.types.matched p isDir).map IgnoreMatch.types) := by
    unfold Ignore.matched combine
    dsimp only
    generalize (Pathutil.stripPrefix "./" path).getD path = p
    generalize (self.inner.overrides.matched p isDir).map IgnoreMatch.override = ov
    generalize self.matchedIgnore p isDir = ig
    generalize (self.inner.types.matched p isDir).map IgnoreMatch.types = ty
    cases self.inner.overrides.isEmpty <;> cases self.hasAnyIgnoreRules <;> cases self.inner.types.isEmpty <;>
      cases ov <;> cases ig <;> cases ty <;> rfl

  /-- info: 'Leangrep.Ignore.Ignore.matched_eq_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms Ignore.matched_eq_combine
  ```
- Do: (1) port the runs into the suites. Suite `gitignore` (`Tests/Gitignore.lean`): rule files
  of one to eight lines drawn from bodies (`a`, `*.a`, `a*`, `*a`, `a/b`, `**/a/b`, `a/**`, `*`,
  `?`, `[ab]`, `**/b/*.a` and the like) with and without a leading `!` or `/` and a trailing
  `/`; every path over `a`, `b`, `.`, `/` of up to four bytes that does not end in `..`; both
  values of `isDir`; `gi.matchedStripped path isDir` against `lastRule gi.globs M isDir` with
  `M i` the `globMatchesB` of rule `i`'s glob (build it from `gi.globs[i].actual` with the
  options of `GitignoreBuilder.addLine`; skip a file that has a glob with an alternation).
  Session 159: 0 of 200,400, of which 55,742 had a deciding rule; record your two counts. The
  program that did it is `gitignoreRun` in `glob/GlobSem.lean`, outside the repository
  (`/home/semar/.cache/leangrep-baselines/phase13-four/`); if it is gone, the description
  above is enough.
  Suite `glob`: a set of at least 500 globs against `globMatchesB` per glob, on paths with a
  file name. (2) Create the module with the text above; prove `matchedStripped_lastRule` (from
  `matchedStripped_spec`: a `find?` over the reversed ascending list of matching indices is the
  `find?` over the reversed range restricted to them; `List.find?_range_eq_some` is in core).
  (3) Write the tasks for the glob half, one per strategy and then the set: `basenameLiteral_spec`
  and `ext_spec` need `Pathutil.rfindByte` as a total recursion (a `while` loop does not unfold:
  "Proof patterns"); the set needs `LawfulBEq ByteArray` and `LawfulHashable ByteArray`
  instances in `LeangrepProofs/Basic.lean` (core has neither, and every `Std.HashMap` lemma
  asks for the second), `private` off `Strategy.isMatchRe` and `GlobSet.addTo`, `GlobSet.new`
  as a fold (its `for` has no `break`; the two loops that
  compile regexes run in `Except`), P13.5's `prefixIds` and `suffixIds`, and the sort and the
  removal of repeats in `matchesCandidate` (`Array.qsort` has no lemmas, `Array.mergeSort` has
  `mergeSort_perm` and `pairwise_mergeSort`: propose the swap if the proof needs it; the result
  is the same on numbers). Do not rewrite a function to make its proof easier (rule 7).
- Done when: the two runs are in their suites and pass, with the counts in PROGRESS.md; the
  two gitignore modules compile with `matchedStripped_spec`, `matchedStripped_lastRule` and
  `matched_eq_combine`, each with its guard, or rule 2 was followed; the following tasks are
  written here.
- Done in session 203 (one session, no split; PROGRESS.md has the numbers). The runs: suite `gitignore`, `precedenceTests` (300 rule files, 100,200 hypothesis checks, 200,400 comparisons of `matchedStripped`
  with `lastRule`, 55,742 with a deciding rule, 0 wrong: the numbers of session 159); suite `glob`, `setSpecTests` (three sets, 1,896 globs, 1,038 (set, path) pairs, 42,129 matches, 0 wrong).
  `LeangrepProofs/Ignore/Gitignore.lean` and `Dir.lean` compile with `matchedStripped_spec`, `matchedStripped_lastRule` and `matched_eq_combine`, each with its guard
  (`[propext, Classical.choice, Quot.sound]`); the two printed proofs needed no change. `matchedStripped_lastRule` is proved by showing the ascending list of matching indices is
  `(List.range n).filter M` (`List.Perm.eq_of_pairwise`, `List.perm_ext_iff_of_nodup`), then `List.find?_filter` and `List.filter_reverse`. The tasks are P13.45 to P13.56, after this entry.

The tasks after P13.15, the glob half (written in session 203 against the tree at `af33e71`). They are P13.45 to P13.56, in file order, and P13.15's text
above is their statement list. Every Lean block of P13.45 to P13.56 was typechecked against that tree with the port changes each task lists applied in a
scratch worktree (`/home/semar/.cache/leangrep-baselines/phase13-orca/p13.15/wt`; the files `Stmts.lean` (P13.15's glob block) and `PlanBlocks.lean` (the blocks below,
extracted by a script) next to it are the text as files; evidence, not a dependency); a block says "compiled with its proofs" or is a statement with `:= by sorry`. The statements **printed in
P13.15's glob block are fixed** (Phase 13 rule 1). A statement a task prints **as a helper** (introduced with "Helper") is a suggestion: it elaborates, it
has not been proved, and the task may change or replace it. Checks run in session 203: the run of each strategy's claim is the line
`glob: semantics: 113560 golden, 2004288 regex, 379432 strategy claims; ...` and `glob: extractors: ...` of suite `glob`; the run of the set is the line
`glob: setspec: 3 sets, 1896 globs (1584 of the regex strategy, 9 strategies in all), 1038 (set, path) pairs, 42129 (glob, path) matches, 0 wrong` that P13.15
added; the run of the precedence is `gitignore: precedence: 300 rule files, 100200 hypothesis checks, 200400 comparisons ... 55742 with a deciding rule ... 0 wrong`.

Facts that shaped the tasks (session 203):
- `Token`'s derived `==` is opaque (PR-16), and `Glob.ext` and `Glob.suffix` still compare tokens with it (PR-16 left them "until a proof about them needs the
  change"; P13.46 and P13.49 are those proofs). The change is the one A-26 accepted ("Q-26: yes we may use matches instead of =="): `x == some .zeroOrMore`
  becomes `x matches some Token.zeroOrMore`. The user said so for these two functions in A-28 ("You can use matches in Glob.ext and Glob.suffix").
- `ByteArray` has `BEq` and `Hashable` instances (`ByteArray.instBEq` is `a.data == b.data`; `ByteArray.hash` is an `opaque`), and both lawful instances are
  provable in four lines (P13.50): `LawfulHashable` follows from `LawfulBEq` because equal arrays are equal.
- `GlobSet.new`'s `for h : i in [0:globs.size]` carries ten tables as a nested pair and yields on every path, so it is a fold (P13.51's `forIn'_range_yield` proves
  that, compiled; `rw` finds the loop in `h`). Its tail is a chain of ten conditionals and, for three strategies, `Except` loops that compile regexes (P13.52).
- The sort in `matchesCandidate` is `Array.qsort`, which has no lemmas: P13.55 needs the swap to `Array.mergeSort` that PR-19 proposes (accepted, A-28, with the user's
  benchmark condition). P13.45 to P13.54 do not depend on it. PR-19's measurements are in DECISIONS.md.
- Where the proofs go: the extractor tasks P13.45 to P13.49 add to `LeangrepProofs/Globset/Glob.lean` (after `componentLiteral_spec`, before the closing `end`); the set
  tasks P13.50 to P13.56 are in a new module `LeangrepProofs/Globset.lean` (the path of `Leangrep/Globset.lean`; `import LeangrepProofs.Globset.Glob`,
  `import LeangrepProofs.AhoCorasick.Packed.RabinKarp`, `import Std.Data.HashMap`; `namespace Leangrep.Globset` then `open Leangrep.AhoCorasick.Packed RegexAutomata`, as the compiled files do; add it to
  `LeangrepProofs.lean`), and the two lawful instances go in `LeangrepProofs/Basic.lean`. Session 203 compiled every Lean block of P13.45 to P13.56 together, in this order, in one file
  (`PlanBlocks.lean`, extracted from this text by a script): 21 blocks, no error and no warning but `sorry`.

### P13.45 `[x]` `Pathutil.rfindByte` total, the file name and extension of a candidate, and `basenameLiteral_spec`
- Depends on: P13.15, P13.18b (`basenameTokens_spec`), P13.19 (`afterLastSlash_spec`, `lastComponent_split`).
- `Candidate.basename` is `(Pathutil.fileName path).getD .empty`, and `fileName` finds the last `/` with `rfindByte`, a `while` loop, which does not unfold
  (Phase 13 "Proof patterns"). This task makes `rfindByte` a total recursion (rule 7, the first kind of change: same behaviour, a function a proof can unfold),
  proves what `fileName` and `fileNameExt` return, and proves `basenameLiteral_spec`. `ext_spec` and `requiredExt_spec` (P13.46, P13.47) use the same lemmas.
- Run first (rule 3): `lake test -- glob` prints `glob: semantics: 113560 golden, 2004288 regex, 379432 strategy claims; on paths ending in `..`: 269 of 8824 claims differ`
  and `glob: 1257 passed, 0 failed, 0 skipped` (session 203); the `basenameLiteral` claim of `semanticsTests` is `s == (c.basename == lit.toUTF8)` on every path of the grid that
  does not end in `..` (and on the empty path): the statement's own form. Nothing to add.
- Port change (rule 7; benchmark gate `walk_ignore_rules walk_ignore_strategies walk_ignore_suffix walk_many_roots tree_files tree_files_pipe tree_type`). In
  `Leangrep/Globset/Pathutil.lean` replace the `private def rfindByte` by (compiled; a scratch run of `lake test -- glob` and `-- gitignore` passed with it):
  ```lean
  /-- The index of the last `b` among the first `i` bytes of `bs` (a total recursion, so that a
  proof can unfold it: a `while` loop does not unfold; PLAN.md P13.45). -/
  def rfindByteBefore (bs : ByteArray) (b : UInt8) : Nat → Option Nat
    | 0 => none
    | i + 1 => if bs[i]! == b then some i else rfindByteBefore bs b i

  /-- The index of the last `b` in `bs`. -/
  def rfindByte (bs : ByteArray) (b : UInt8) : Option Nat := rfindByteBefore bs b bs.size
  ```
  (`private` is gone so that the proof module can name it.) Nothing else changes. Session 203 measured this change together with P13.46, P13.49, P13.50 and P13.55's in one scratch
  binary (DECISIONS.md PR-19): no case is more than 6% over the base.
- Statements. Paste into `LeangrepProofs/Globset/Glob.lean`:
  ```lean
  /-- The paths the strategies are right about: empty, or with a file name (`Pathutil.fileName`
  gives none to a path whose last component is `..`, as Rust's `file_name`). -/
  def HasName (p : ByteArray) : Prop := p.isEmpty = true ∨ (Pathutil.fileName p).isSome = true

  theorem basenameLiteral_spec (g : Glob) (lit : String) (h : g.basenameLiteral = some lit) (p : ByteArray)
      (hp : HasName p) : GlobMatches g p ↔ (Candidate.fromBytes p).basename = lit.toUTF8 := by sorry
  ```
  Helpers (compiled, with `sorry`; change them freely):
  ```lean
  theorem rfindByteBefore_eq_some (bs : ByteArray) (b : UInt8) (n i : Nat) :
      Pathutil.rfindByteBefore bs b n = some i ↔ i < n ∧ bs[i]! = b ∧ ∀ j, i < j → j < n → bs[j]! ≠ b := by sorry

  theorem rfindByteBefore_eq_none (bs : ByteArray) (b : UInt8) (n : Nat) :
      Pathutil.rfindByteBefore bs b n = none ↔ ∀ j, j < n → bs[j]! ≠ b := by sorry

  theorem fileName_eq (p : ByteArray) (hp : p.isEmpty = false) :
      Pathutil.fileName p =
        if Pathutil.lastComponent p = "..".toUTF8 then none else some (Pathutil.lastComponent p) := by sorry

  theorem basename_eq (p : ByteArray) : (Candidate.fromBytes p).basename = (Pathutil.fileName p).getD .empty := rfl

  theorem ext_eq (p : ByteArray) :
      (Candidate.fromBytes p).ext = (Pathutil.fileNameExt (Candidate.fromBytes p).basename).getD .empty := rfl
  ```
- How: (1) `rfindByteBefore_eq_some` by induction on `n` (`rw [Pathutil.rfindByteBefore]`, `split`, `omega` on `i < n + 1`); the `none` form likewise. (2) `fileName_eq`: `fileName` is
  `if path.isEmpty then none else let lastSlash := (rfindByte path 47).map (· + 1) |>.getD 0; let got := path.extract lastSlash path.size; ...`. By (1) `lastSlash` is
  `Pathutil.afterLastSlash p p.size` (induction on the bound, the recursion of `afterLastSlash` and of `rfindByteBefore` are the same; `slash_toUInt8` turns `'/'.toUInt8` into 47), which is how
  `lastComponent` starts. (3) `basenameLiteral_spec`: `h` unfolds to `g.basenameTokens = some rest` and `literalString rest = some lit` (`Option` `do`: `Option.bind_eq_some_iff`);
  `literalString_eq` (P13.17) gives the tokens as literals with `lit` their characters, so `lit ≠ ""` (`rest` is not empty: a guard of `basenameTokens`, read by
  `basenameTokens_tokens`) and `lit` has no `/` (`basenameTokens_tokens` again). Split `p` with `lastComponent_split` into `pre ++ base`; `basenameTokens_spec` turns `Matches g.tokens (pre ++ base)` into
  `Matches rest base`, and `matches_literals_iff` (case-sensitive: `basenameTokens` guards `caseInsensitive`) into `base = lit` as bytes. `GlobMatches` also has the disjunct `g.tokens = #[.recursivePrefix]`: false, the
  tokens have `rest ≠ #[]` after the first. Then `HasName p`: `p` empty makes both sides false (`lit ≠ ""`, `basename = .empty`); `p` not empty and `fileName p` some gives, by `fileName_eq`, `basename = lastComponent p`.
- Done when: `rfindByte` is the total recursion above; `basenameLiteral_spec` is proved as printed, with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass; the
  benchmark gate named above passes (rule 7; record base and new binary sha256).
- Done in session 204 (one session, no split; PROGRESS.md has the numbers). `rfindByteBefore` and `rfindByte` are as printed in `Leangrep/Globset/Pathutil.lean`. `HasName`, `basenameLiteral_spec`
  (guard: `[propext, Classical.choice, Quot.sound]`) and the helpers `rfindByteBefore_eq_some`, `rfindByteBefore_eq_none`, `fileName_eq`, `basename_eq`, `ext_eq` are in `LeangrepProofs/Globset/Glob.lean`; added
  helpers: `rfindByteBefore_slash` (`rfindByteBefore p 47 n`, plus one, is `afterLastSlash p n`), `byteArray_beq_iff` (`==` on `ByteArray` is `=`), `basenameTokens_ne` (`rest` is not empty),
  `basename_of_hasName` (`HasName p` gives `basename = lastComponent p`). `basenameLiteral_spec` is `matches_basename`, `basenameTokens_spec` and `matches_literals_iff` on the `lastComponent_split` of the path;
  `lit ≠ ""` was not needed. Gate: no case more than 6% slower (1 ms of 16).

### P13.46 `[x]` `ext_spec`: the guards of `Glob.ext` read by `matches`
- Depends on: P13.45 (`HasName`, `rfindByteBefore_eq_some`, `fileName_eq`, `ext_eq`).
- `Glob.ext` still compares tokens with `==` (three places), which is opaque (PR-16), so its guards cannot be read. This task makes the swap PR-16 deferred and A-26 allows, and A-28 (the user's explicit word for `Glob.ext` and `Glob.suffix`)
  (`Glob.suffix`'s two places are P13.49's). The glob `**/*.rs` (or `*.rs` without `literal_separator`) matches a path exactly when its extension, the part of the file name from its last `.`, is `.rs`.
- Run first (rule 3): the `ext` claim of `semanticsTests` (`s == (c.ext == ext.toUTF8)`, on the grid's paths that do not end in `..`, and on the empty path); session 203's line is the one P13.45 quotes. Nothing to add.
- Port change (rule 7; gate `walk_ignore_rules walk_ignore_strategies walk_ignore_suffix tree_files`; the guards run once per glob when a set is built). In `Glob.ext` of
  `Leangrep/Globset/Glob.lean` (compiled; the scratch binary of session 203 passed `lake test -- glob`):
  ```lean
    let start := if (ts[0]? matches some Token.recursivePrefix) then 1 else 0
    -- Without a recursive prefix, `*` only counts if it can match a `/`.
    guard ((ts[start]? matches some Token.zeroOrMore) && !(start == 0 && g.opts.literalSeparator))
    guard (ts[start + 1]? matches some (Token.literal '.'))
  ```
  in place of the three lines they replace; add to the comment above the function "`matches`, not `==`: PR-16, A-26" as the other extractors have.
- Statement: P13.15's `ext_spec`, exactly:
  ```lean
  theorem ext_spec (g : Glob) (ext : String) (h : g.ext = some ext) (p : ByteArray) (hp : HasName p) :
      GlobMatches g p ↔ (Candidate.fromBytes p).ext = ext.toUTF8 := by sorry
  ```
  Helper (compiled, with `sorry`): what `g.ext = some ext` says about the tokens:
  ```lean
  theorem ext_tokens (g : Glob) (ext : String) (h : g.ext = some ext) :
      g.opts.caseInsensitive = false ∧ ∃ (pre : List Token) (rest : List Char),
        (pre = [.recursivePrefix, .zeroOrMore] ∨ (pre = [.zeroOrMore] ∧ g.opts.literalSeparator = false)) ∧
        g.tokens.toList = pre ++ .literal '.' :: rest.map Token.literal ∧
        '.' ∉ rest ∧ '/' ∉ rest ∧ ext = String.ofList ('.' :: rest) := by sorry
  ```
- How: (1) `ext_tokens`: unfold `Glob.ext` (`Option` `do`, `guard`), `matches_zeroOrMore_eq` and `matches_recursivePrefix_eq` (P13.19) read the three guards, `Array.foldlM` over the rest with `foldlM_literalString`'s pattern
  (P13.17: an induction on the list that tracks the accumulated `String`). (2) The glob matches `p` iff `p` ends with the bytes of `ext` (`'.'` then `rest`): `**/*` + run with `literalSeparator = true` (the `*` does not cross a `/`) means
  the file name ends with them (the shape of `baseSuffix_spec`, P13.18b: `basenameTokens_spec` applies when `literalSeparator` holds, with `pre` and `base` from `lastComponent_split`); `*` + run without `literalSeparator` (alone, or after the `**/`)
  crosses `/` too, and the path itself ends with them, by `matches_recursivePrefix_cons_iff` (if present), `matches_zeroOrMore_cons_iff` and `matches_literals_iff` directly (no `basenameTokens_spec`: its hypothesis needs `literalSeparator`). (3) The extension of `p` is the bytes from the last `.` of `basename`: with `rfindByteBefore_eq_some`, the last `.` of a file
  name that ends with `.` ++ `rest` (no `.` in `rest`: every byte of `utf8EncodeChar c` for `c ≠ '.'` differs from 46, the pattern of `not_sep_enc`) is the one before `rest`. (4) `HasName p`: empty `p`: both sides false
  (`ext` is not empty); else `fileName_eq`.
- Done when: `Glob.ext` has the `matches` guards; `ext_spec` is proved as printed, with its axiom guard; the four commands and the gate pass. May split (rule 4): `ext_tokens` and the port change first.
- Done in session 213 (one session, no split; PROGRESS.md has the numbers). `Glob.ext` has the printed `matches` guards and the comment (PR-16, A-26, A-28). `ext_tokens` and `ext_spec` are in
  `LeangrepProofs/Globset/Glob.lean` as printed (guards: `[propext, Classical.choice, Quot.sound]`). Added helpers: `foldlM_ext_toList` (the tail fold of `Glob.ext`), `lastComponent_suffix` (a suffix without `/`
  of a path is a suffix of its last component), `ext_of_suffix` (the extension of a path ending in `.` ++ `F`, lifted out of `requiredExt_spec`'s proof, which is unchanged) and `ext_suffix` (the converse). The proof reads the
  three guards after `generalize`-ing the token array to a list (`rcases` on `Array`), then `ext_spec` shows `Matches` is "ends with the bytes of `ext`": forward by `matches_run_suffix`, back by
  `matches_recursivePrefix_cons_iff` with `lastComponent_split` or `matches_zeroOrMore_cons_iff`. Gate: no case slower than the base.

### P13.47 `[x]` `requiredExt_spec`: a loop with `break` and an early `return`
- Depends on: P13.45.
- The strategy `requiredExtension ext` files a glob under `ext` and runs its regex only on a path of that extension; the claim is only the necessary direction, and the regex stays a tested hypothesis
  (P13.54). `Glob.requiredExt` reads the tokens from the end with a `for` loop that `break`s at the first `.` and `return`s `none` at a `/` or a token that is not a literal: a loop that does not reduce to a
  fold (Phase 13 "Proof patterns").
- Run first (rule 3): the `requiredExt` claim of `semanticsTests` (`!s || c.ext == ext.toUTF8`); session 203's line (P13.45). Nothing to add.
- No port change.
- Statement: P13.15's `requiredExt_spec`, exactly:
  ```lean
  /-- Necessary only: the strategy still runs the glob's regex. -/
  theorem requiredExt_spec (g : Glob) (ext : String) (h : g.requiredExt = some ext) (p : ByteArray) (hp : HasName p) :
      GlobMatches g p → (Candidate.fromBytes p).ext = ext.toUTF8 := by sorry
  ```
  Helper (compiled, with `sorry`):
  ```lean
  theorem requiredExt_tokens (g : Glob) (ext : String) (h : g.requiredExt = some ext) :
      g.opts.caseInsensitive = false ∧ ∃ (pre : List Token) (rest : List Char),
        g.tokens.toList = pre ++ .literal '.' :: rest.map Token.literal ∧
        '.' ∉ rest ∧ '/' ∉ rest ∧ ext = String.ofList ('.' :: rest) := by sorry
  ```
- How: (1) `requiredExt_tokens`: unfold, `rw [← Array.forIn_toList, Array.toList_reverse]`, and prove by induction on the list `l = g.tokens.toList.reverse` a statement about the loop with the accumulator `ext`
  generalized (the loop's `ForInStep.done`/`yield` and the early `return` are one `Option`/`Id` computation; P13.15's `forIn_return_find` is the model for the `return`; the `break` is a `done` with the accumulator). A suggestion:
  define the loop's functional form `req : List Token → List Char → Option (List Char)` (`req [] acc = none`-ish, `req (.literal '/' :: _) _ = none`, `req (.literal c :: ts) acc = if c = '.' then some (c :: acc) else req ts (c :: acc)`,
  `req (_ :: _) _ = none`), show the loop is `req`, and prove `req_spec` by induction. (2) `GlobMatches g p`: `g.tokens ≠ #[.recursivePrefix]` (the last token is `.`), so `Matches (pre ++ lits)`;
  the literals match a suffix of `p` (`matches_run_append_of`, P13.18b, reads a run at the end). (3) as P13.46's steps (3) and (4).
- Done when: `requiredExt_spec` is proved as printed, with its axiom guard; the four commands pass. May split: `requiredExt_tokens` first.
- Done in session 205 (one session, no split, no port change). `requiredExt_tokens` and `requiredExt_spec` are in `LeangrepProofs/Globset/Glob.lean` as printed (guards: `[propext, Classical.choice, Quot.sound]`).
  Added helpers: `reqLoop` (the loop's functional form, as suggested), `forIn_reqLoop` (the `forIn` over a list is `reqLoop`; `erw`, because a `rw` does not see the loop through the `have` binders), `reqLoop_spec`, `reqLoop_some`,
  `matches_run_suffix` (a run of literals at the end of the tokens consumes the last bytes of the match: induction on the `Matches` derivation, the converse of `matches_run_append`'s head case), `toUTF8_ofList`,
  `litBytes_map_literal`, `dot_toUInt8`, `not_dot_enc`. P13.46's step (3), the extension of a path that ends with `.` ++ `rest` (no `.`, no `/` in `rest`), is inside `requiredExt_spec` (via `lastComponent_split`, `rfindByteBefore_eq_some`
  and `fileNameExt`), not a separate lemma: P13.46 may lift it out.

### P13.48 `[x]` `prefix_spec` and `prefix_ne_empty`: keyed on the strategy
- Depends on: P13.17 (`literal_spec`, `literalString_eq`), P13.19 (`startsWith_iff`).
- `MatchStrategy.new g = .prefix pre` means `g.basenameLiteral`, `g.literal` and `g.ext` are all `none` and `g.prefix = some pre`; the first two being `none` is what excludes a glob of literals only (`a`: its
  prefix is `a`, and the claim is false at path `aa`; PLAN.md P13.15 "What changed"). The claim is for every path (no `HasName`).
- Run first (rule 3): the `prefix` claim of `semanticsTests` is keyed on `MatchStrategy.new g` (`.prefix pre => s == Strategy.startsWith pre.toUTF8 p`): in the 379,432 of session 203's line. Nothing to add.
- No port change.
- Statements: P13.15's, exactly:
  ```lean
  /-- **Keyed on the strategy `GlobSet.new` dispatches on, not on `Glob.prefix`.** `Glob.prefix`
  and `Glob.suffix` also answer for a glob that is all literals (`a` gives the prefix `a` and the
  suffix `a`), where the claim is false (path `aa`; run: 3,936 and 3,590 failures keyed on the
  extractor, 0 keyed on the strategy or with `g.literal = none`). It is the order of the cascade in
  `MatchStrategy.new` (the literal strategies first) that makes the two strategies right. -/
  theorem prefix_spec (g : Glob) (pre : String) (h : MatchStrategy.new g = .prefix pre) (p : ByteArray) :
      GlobMatches g p ↔ Strategy.startsWith pre.toUTF8 p = true := by sorry

  /-- `GlobSet.new` drops a strategy whose searcher is `none`; `RabinKarp.new` is `none` only for no
  needles or an empty needle, and these never are empty. -/
  theorem prefix_ne_empty (g : Glob) (pre : String) (h : g.prefix = some pre) : pre ≠ "" := by sorry
  ```
  Helper (compiled, with `sorry`):
  ```lean
  theorem prefix_tokens (g : Glob) (pre : String) (h : g.prefix = some pre) :
      g.opts.caseInsensitive = false ∧ pre ≠ "" ∧ ∃ lits : List Char,
        (g.tokens.toList = lits.map Token.literal ++ [.zeroOrMore] ∧ g.opts.literalSeparator = false ∧
          pre = String.ofList lits) ∨
        (g.tokens.toList = lits.map Token.literal ++ [.recursiveSuffix] ∧ pre = String.ofList (lits ++ ['/'])) ∨
        (g.tokens.toList = lits.map Token.literal ∧ pre = String.ofList lits) := by sorry
  ```
- How: `prefix_tokens` and `prefix_ne_empty` (its second conjunct) by unfolding `Glob.prefix` (`Option` `do`; `match` on `ts.back?`; the last line `if lit.isEmpty then none`); `literalString_eq` for the literals.
  `prefix_spec`: unfold `MatchStrategy.new` (`h` is the `if let` cascade: `split at h` four times, the three `none` facts come from the failed `if let`s) and use the helper. The third shape (all literals) contradicts
  `g.literal = none`: `literalString g.tokens = some s` with `s` not empty makes `g.literal = some s` (`Glob.literal` is that and the case guard). The first: `Matches (lits ++ [.zeroOrMore]) w` with `*` free to cross
  `/` (`literalSeparator = false`) is `w = lits ++ r`; `matches_zeroOrMore_cons_iff` and `matches_literals_iff`, then `startsWith_iff`. The second: `lits ++ [.recursiveSuffix]` is `lits ++ 47 :: r`
  (`matches_recursiveSuffix_cons_iff`), which is `startsWith (lits ++ [47])`. (`g.tokens = #[.recursivePrefix]` cannot occur: it has no literal.)
- Done when: `prefix_spec` and `prefix_ne_empty` are proved as printed, each with its axiom guard; the four commands pass.
- Done in session 206 (one session, no split, no port change). `prefix_tokens`, `prefix_spec` and `prefix_ne_empty` are in `LeangrepProofs/Globset/Glob.lean` as printed (guards: `[propext, Classical.choice, Quot.sound]`).
  Added helpers: `foldlM_literal_toList` and `literalString_toList` (a run `literalString` reads is `s.toList.map .literal`), `foldlM_literal_of` and `literalString_map_literal` (the converse; `foldlM_literal_of` takes the step
  function `f` as a variable with `hf`, because a `match` written in a lemma is a different matcher from the one in `literalString` and `rw` does not see through it), `matches_zeroOrMore_prefix`, `matches_recursiveSuffix_prefix`.
  `prefix_spec` uses only `g.basenameLiteral = none`, `g.literal = none` and `g.prefix = some pre` from the cascade (`g.ext = none` is not needed): the cascade is read by `cases` on each extractor and `repeat' split at h` for the
  tail; the all-literals shape is excluded by `literal = none` through `literalString_map_literal`.

### P13.49 `[x]` `suffix_spec` and `suffix_ne_empty`: the guards of `Glob.suffix` read by `matches`
- Depends on: P13.48 (the method), P13.19 (`endsWith_iff`).
- As P13.46 for `Glob.suffix`'s two `==` (`first == .recursivePrefix`, `t == .zeroOrMore`), allowed by A-26 and A-28 (the user's explicit word for `Glob.ext` and `Glob.suffix`), and as P13.48 for the cascade: a glob of literals only is excluded by `g.literal = none`.
- Run first (rule 3): the `suffix` claim of `semanticsTests` (`.suffix suf comp => s == (endsWith ∨ (comp ∧ p = (suf.drop 1)))`): in session 203's 379,432. Nothing to add.
- Port change (rule 7; gate `walk_ignore_rules walk_ignore_strategies walk_ignore_suffix tree_files`). In `Glob.suffix` (compiled):
  ```lean
      if (first matches Token.recursivePrefix) then
  ```
  and
  ```lean
    let start ← if (t matches Token.zeroOrMore) then
  ```
  in place of the two lines they replace; one comment line "`matches`, not `==`: PR-16, A-26" above the function.
- Statements: P13.15's, exactly:
  ```lean
  theorem suffix_spec (g : Glob) (suf : String) (comp : Bool) (h : MatchStrategy.new g = .suffix suf comp) (p : ByteArray) :
      GlobMatches g p ↔ (Strategy.endsWith suf.toUTF8 p = true ∨ (comp = true ∧ p = (suf.drop 1).toString.toUTF8)) := by sorry

  theorem suffix_ne_empty (g : Glob) (suf : String) (comp : Bool) (h : g.suffix = some (suf, comp)) : suf ≠ "" := by sorry
  ```
  Helper (compiled, with `sorry`): the four shapes of the tokens (the first is the all-literal glob, which `g.literal = none` excludes):
  ```lean
  theorem suffix_tokens (g : Glob) (suf : String) (comp : Bool) (h : g.suffix = some (suf, comp)) :
      g.opts.caseInsensitive = false ∧ suf ≠ "" ∧ ∃ lits : List Char,
        (g.tokens.toList = lits.map Token.literal ∧ suf = String.ofList lits ∧ comp = false) ∨
        (g.tokens.toList = .zeroOrMore :: lits.map Token.literal ∧ g.opts.literalSeparator = false ∧
          suf = String.ofList lits ∧ comp = false) ∨
        (g.tokens.toList = .recursivePrefix :: lits.map Token.literal ∧ lits ≠ [] ∧
          suf = String.ofList ('/' :: lits) ∧ comp = true) ∨
        (g.tokens.toList = .recursivePrefix :: .zeroOrMore :: lits.map Token.literal ∧ g.opts.literalSeparator = false ∧
          suf = String.ofList lits ∧ comp = false) := by sorry
  ```
- How: `suffix_tokens` by unfolding with the two `matches_*_eq` lemmas (P13.19); `suffix_ne_empty` is its second conjunct. `suffix_spec` by cases: shape 2 and 4: `Matches (.zeroOrMore :: lits)` is `w = r ++ lits`, `endsWith_iff`
  (shape 4's `**/` before the `*` also matches an empty `w`: `matches_recursivePrefix_cons_iff` with `w = []`); shape 3: `**/` then a literal run containing the text of `suf` after the `/`: the path is that text, or ends with `/` ++ it
  (`matches_recursivePrefix_cons_iff`: the part before is empty or ends in `/`), which is the two disjuncts; with `comp = true`, `(suf.drop 1).toString` is the literal's text.
- Done when: `Glob.suffix` has the `matches` guards; `suffix_spec` and `suffix_ne_empty` are proved as printed, each with its axiom guard; the four commands and the gate pass. May split: `suffix_tokens` and the port change first.
- Done in session 214 (one session, no split). `Glob.suffix` has the printed `matches` guards and the comment (PR-16, A-26, A-28). `suffix_tokens`, `suffix_spec` and `suffix_ne_empty` are in
  `LeangrepProofs/Globset/Glob.lean` as printed (guards: `[propext, Classical.choice, Quot.sound]`). Added helpers: `literalString_cons_nonliteral` (a list whose head is not a literal is not read),
  `matches_star_suffix`, `matches_recPrefix_star_suffix` (shapes 2 and 4: the path ends with the literals) and `matches_recPrefix_lits` (shape 3: `47 :: F` ends the path, or the path is `F`).
  `suffix_tokens` splits the token list by cases on its first two tokens before it simplifies (a `simp` first leaves the `let` tuple unreadable); `suffix_spec` reads the cascade as `prefix_spec` does
  (`g.suffix = some _` and `g.literal = none`), and the all-literals shape is excluded by `literal = none`. Gate: the new binary is byte-identical to the base (same sha256, checked by also building the tree
  without the port change: the generated C differs, two calls of `instBEqToken_beq` become tag tests, the linked binary does not), so no case is slower.

### P13.50 `[x]` The `ByteArray` instances, `private` off, and the filing function `addTo`
- Depends on: nothing of P13.45 to P13.49 (it may run first); P13.2 (`Basic.lean`).
- Every `Std.HashMap` lemma asks for `EquivBEq` and `LawfulHashable`, which core has for no `ByteArray` key: this task adds both instances and the lemma about the one function that fills a table.
- Run first (rule 3): nothing is computed that is not already tested; the check is that the module compiles.
- Port change (rule 7; gate `walk_ignore_rules walk_ignore_strategies`): `private` is removed from `Strategy.isMatchRe` and from `GlobSet.addTo` in `Leangrep/Globset.lean` (a definition a proof module cannot
  name otherwise). Nothing else changes; session 203's scratch binary has it.
- Instances, for `LeangrepProofs/Basic.lean` (compiled with their proofs; `EquivBEq` comes from `LawfulBEq`):
  ```lean
  instance : LawfulBEq ByteArray where
    eq_of_beq {a b} h := ByteArray.ext (eq_of_beq (show (a.data == b.data) = true from h))
    rfl {a} := show (a.data == a.data) = true from beq_self_eq_true a.data

  instance : LawfulHashable ByteArray where
    hash_eq a b h := by rw [eq_of_beq h]
  ```
  (They go in namespace `Leangrep.Proofs`, as the file's other declarations; an instance is global.) Then, for `LeangrepProofs/Globset.lean` (compiled, with its proof):
  ```lean
  theorem addTo_getD (m : Std.HashMap ByteArray (Array Nat)) (key : String) (i : Nat) (k : ByteArray) :
      (GlobSet.addTo m key i).getD k #[] = if key.toUTF8 = k then (m.getD k #[]).push i else m.getD k #[] := by
    unfold GlobSet.addTo
    rw [Std.HashMap.getD_alter]
    by_cases h : key.toUTF8 = k
    · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
    · have h' : ¬ (key.toUTF8 == k) = true := by simpa using h
      simp only [h', h, Bool.false_eq_true, ite_false]
  ```
  Also prove `contains_addTo` if a later task needs it (`Std.HashMap.contains_alter`), and the same for `Std.HashMap.alter` as `requiredExtension` files it (`alter ext.toUTF8 fun v => some ((v.getD #[]).push (i, g.regex))`): `getD_alter` applies as above.
- Done when: the two instances are in `Basic.lean` and `addTo_getD` is in `LeangrepProofs/Globset.lean` (imported by `LeangrepProofs.lean`) with no `sorry`; the four commands and the gate pass. No theorem of a "done when" line needs a guard here.
- Done in session 207 (one session, no split). The port change (`private` off `Strategy.isMatchRe` and `GlobSet.addTo`), the two `ByteArray` instances (`Basic.lean`) and `addTo_getD` (`LeangrepProofs/Globset.lean`, axioms `[propext, Classical.choice, Quot.sound]`) are in; `contains_addTo` and the `alter` lemma were not proved (no later task P13.51 to P13.56 is seen to need them beyond `addTo_getD`; P13.51 may add them). Gate: both cases `ok`, ratios 1.00.

### P13.51 `[x]` `GlobSet.new`: the loop is a fold, and what the ten tables hold
- Depends on: P13.50.
- `GlobSet.new` files each glob under its strategy in ten tables (`lits`, `baseLits`, `exts`, `prefixes`, `suffixes`, `requiredExts`, `basePrefixes`, `baseSuffixes`, `components`, `regexes`) with `for h : i in [0:globs.size]`,
  carrying them as a nested pair. The body yields on every path, so the loop is a fold over `List.range globs.size`. This task proves that and what each table holds afterwards: the indices filed under each key, ascending.
- Run first (rule 3): add to `Tests/Glob.lean` (suite `glob`) a check of the tables through the strategies of a built set: for the sets of `setSpecTests` (three, 1,896 globs) and, for each `Strategy.literal m` and each key `k` of
  `m` (`m.toList`), that `(m.getD k #[]).toList` is the ascending list of the indices of the globs whose strategy files them under `k` (a `.literal` glob under its literal, a `.suffix _ true` glob under its suffix without the first character);
  and likewise for the `basenameLiteral` and `extension` maps, and for `prefix`, `suffix`, `basenamePrefix`, `basenameSuffix` the `lits` array (`(pre.toUTF8, i)` for each such glob in order). Record the counts of keys and globs
  checked in PROGRESS.md. (The tests may read a table's field because each `Strategy` constructor holds it.)
- No port change.
- Helper (compiled; the loop lemma has its proof, the rest `sorry`; change the statements freely). The loop:
  ```lean
  /-- A `for h : i in [0:n]` loop whose body always yields is a fold over `List.range n`. -/
  theorem forIn'_range_yield {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (n : Nat) (init : β)
      (body : (i : Nat) → i ∈ [0:n] → β → m (ForInStep β)) (f : Nat → β → β)
      (hb : ∀ i h s, body i h s = pure (ForInStep.yield (f i s))) :
      forIn' [0:n] init body = pure (List.foldl (fun s i => f i s) init (List.range n)) := by
    have hbody : body = fun i h s => pure (ForInStep.yield (f i s)) := by
      funext i h s; exact hb i h s
    subst hbody
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size, List.forIn'_pure_yield_eq_foldl]
    have : (n - 0 + 1 - 1) / 1 = n := by omega
    rw [this, List.foldl_attach (f := fun b x => f x b), List.range_eq_range']
  ```
  The tables and the body of the loop as a function (compiled; `new_loop` below shows that `rw` finds the loop in `GlobSet.new`'s unfolded definition and the side goal is `cases` on the strategy):
  ```lean
  abbrev Tables := Std.HashMap ByteArray (Array Nat) × Std.HashMap ByteArray (Array Nat) × Std.HashMap ByteArray (Array Nat) ×
    Array (ByteArray × Nat) × Array (ByteArray × Nat) × Std.HashMap ByteArray (Array (Nat × String)) ×
    Array (ByteArray × Nat) × Array (ByteArray × Nat) × Array (ByteArray × Nat × String) × Array (Nat × String)

  def fileOne (g : Glob) (i : Nat) (s : Tables) : Tables :=
    match MatchStrategy.new g with
    | .literal lit => (GlobSet.addTo s.1 lit i, s.2)
    | .basenameLiteral lit => (s.1, GlobSet.addTo s.2.1 lit i, s.2.2)
    | .extension ext => (s.1, s.2.1, GlobSet.addTo s.2.2.1 ext i, s.2.2.2)
    | .prefix pre => (s.1, s.2.1, s.2.2.1, s.2.2.2.1.push (pre.toUTF8, i), s.2.2.2.2)
    | .suffix suffix component =>
      ((if component then GlobSet.addTo s.1 (suffix.drop 1).toString i else s.1), s.2.1, s.2.2.1, s.2.2.2.1,
        s.2.2.2.2.1.push (suffix.toUTF8, i), s.2.2.2.2.2)
    | .requiredExtension ext =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
        s.2.2.2.2.2.1.alter ext.toUTF8 (fun v => some ((v.getD #[]).push (i, g.regex))), s.2.2.2.2.2.2)
    | .basenamePrefix lit =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1.push (lit.toUTF8, i), s.2.2.2.2.2.2.2)
    | .basenameSuffix lit =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1.push (lit.toUTF8, i), s.2.2.2.2.2.2.2.2)
    | .component lit =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.1.push (lit.toUTF8, i, g.regex), s.2.2.2.2.2.2.2.2.2)
    | .regex =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.push (i, g.regex))

  def fileAll (globs : Array Glob) : Tables :=
    List.foldl (fun s i => fileOne globs[i]! i s) (∅, ∅, ∅, #[], #[], ∅, #[], #[], #[], #[]) (List.range globs.size)

  theorem new_loop (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set) (hne : globs.isEmpty = false) :
      True := by
    unfold GlobSet.new at h
    simp only [hne, Bool.false_eq_true, ite_false] at h
    rw [forIn'_range_yield globs.size _ _ (fun i s => fileOne globs[i]! i s)] at h
    · sorry -- here `h` has `pure (List.foldl ...)` in place of the loop; `simp only [pure_bind] at h` then goes on
    · intro i hi s
      have hi' : i < globs.size := hi.2.1
      simp only [getElem!_pos globs i hi']
      unfold fileOne
      generalize MatchStrategy.new globs[i] = st
      cases st
      case suffix suf comp => cases comp <;> rfl
      all_goals rfl
  ```
  What the tables hold (compiled, with `sorry`; one table shown as the pattern, the other nine are alike; the `suffix` strategy with `component = true` is filed also in `lits`, hence the second case of `filedLiteral`):
  ```lean
  def filedLiteral (globs : Array Glob) (key : ByteArray) : List Nat :=
    (List.range globs.size).filter fun i =>
      match MatchStrategy.new globs[i]! with
      | .literal lit => lit.toUTF8 = key
      | .suffix suf true => (suf.drop 1).toString.toUTF8 = key
      | _ => false

  theorem fileAll_lits (globs : Array Glob) (key : ByteArray) :
      ((fileAll globs).1.getD key #[]).toList = filedLiteral globs key := by sorry

  theorem fileAll_prefixes (globs : Array Glob) :
      (fileAll globs).2.2.2.1.toList =
        (List.range globs.size).filterMap fun i =>
          match MatchStrategy.new globs[i]! with
          | .prefix pre => some (pre.toUTF8, i)
          | _ => none := by sorry
  ```
- How: prove each table's statement for `List.foldl ... (List.range N)` for every `N` by induction on `N` (`List.range_succ`, `List.foldl_append`; `filter`/`filterMap` of `range N ++ [N]`; `addTo_getD` for a key, the `if` of `addTo_getD` decides between the glob's own key and the others;
  `Array.toList_push`); then specialize to `N = globs.size`. `fileAll` is `fileOne` at every index, `(fileOne g i s).k` for table `k` is by `unfold fileOne; split` (or `cases` on `MatchStrategy.new g`).
- Done when: the ten table lemmas are proved (names `fileAll_lits`, `fileAll_baseLits`, `fileAll_exts`, `fileAll_prefixes`, `fileAll_suffixes`, `fileAll_requiredExts`, `fileAll_basePrefixes`, `fileAll_baseSuffixes`, `fileAll_components`,
  `fileAll_regexes`), `new_loop`'s `rw` is used by P13.52, the run above is in suite `glob` and passes with its counts in PROGRESS.md; the four commands pass. May split (rule 4): the first five tables, then the last five.
- Done in session 208 (one session, no split; no port change). `forIn'_range_yield`, `fileOne`, `fileAll`, `new_loop` (its `rw` and side goal compile; the conclusion is `True`, P13.52 copies the `rw`) and the ten `fileAll_*` lemmas are in
  `LeangrepProofs/Globset.lean`, each of the ten with a guard `[propext, Classical.choice, Quot.sound]`. The run is `tablesCheck` in `Tests/Glob.lean`, called from `setSpecTests`: all ten tables (the four maps by key, the five arrays in order,
  the regex table by index) for each of the three sets; counts in PROGRESS.md. Helpers: `fileN`, `fileN_succ`, `alter_push_getD` (the `alter` lemma P13.50 left), `filterMap_key`, `arr_table`, `map_table`.

### P13.52 `[x]` `GlobSet.new`: the set's strategies are the populated tables
- Depends on: P13.51, P13.48 (`prefix_ne_empty`; the needles of `prefixes` are not empty), P13.49 (`suffix_ne_empty`), P13.5 (`RabinKarp.new`).
- After the loop `GlobSet.new` pushes a strategy for each table that is not empty (the three with a `RabinKarp` searcher only if `RabinKarp.new` or `newSuffix` of the needles is `some`: `none` for no needles or an empty needle) and compiles the regexes
  of three strategies in `Except`. This task proves the set holds exactly those strategies, with the tables of `fileAll`, and that every regex it holds is `newRegex` of its glob's regex.
- Run first (rule 3): P13.51's run (the `Strategy` tables) covers the first half; add to it that for every built set the strategies listed are the populated kinds and in Rust's order (extension, basename literal, literal, suffix,
  prefix, basename suffix, basename prefix, required extension, component, regex), counting sets and strategies in PROGRESS.md.
- No port change.
- Helper (compiled, with `sorry`; the statements of the other eight strategies are alike; fix the first two by `new_len` and `new_strats_literal` and write the rest the same way):
  ```lean
  theorem GlobSet.new_len (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set) :
      set.len = globs.size := by sorry

  theorem GlobSet.new_strats_literal (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hne : globs.isEmpty = false) :
      (∀ m, Strategy.literal m ∈ set.strats.toList → m = (fileAll globs).1) ∧
      ((fileAll globs).1.isEmpty = false → Strategy.literal (fileAll globs).1 ∈ set.strats.toList) := by sorry

  theorem GlobSet.new_strats_prefix (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hne : globs.isEmpty = false) :
      (∀ lits rk, Strategy.prefix lits rk ∈ set.strats.toList →
        lits = (fileAll globs).2.2.2.1 ∧ RabinKarp.new (lits.map (·.1)) = some rk) ∧
      (∀ rk, RabinKarp.new ((fileAll globs).2.2.2.1.map (·.1)) = some rk →
        Strategy.prefix (fileAll globs).2.2.2.1 rk ∈ set.strats.toList) := by sorry
  ```
  For the three compiled strategies state it with the regexes: `requiredExtension m` has, for every key, entries `(i, re)` in the order of the table's `(i, regex)` with `newRegex globs[i]!.regex = .ok re` (`g.regex` is `g.re`);
  `component lits rk` the same with `(lit, i, re)`; `regex rs` with `(i, re)`.
- How: `unfold GlobSet.new at h`, the `rw [forIn'_range_yield ...] at h` of P13.51, `simp only [pure_bind] at h`, then `generalize fileAll globs = t at h` (with its ten fields named by `obtain ⟨a, b, c, d, e, f, g', h', i', j⟩ := t`): the tail is a
  nest of `if` and `match` on `RabinKarp.new ...`; `split at h` for each (they are on conditions of the tables), `simp at h` where the branch is impossible. `Except.ok.injEq` then gives `set.strats` as a literal array of pushes
  (`Array.toList_push`). The loops that compile regexes (`forIn` over `requiredExts.toList` with an inner `forIn` in `Except`, and the `Array.mapM`s) are `Except` computations whose success is the hypothesis: prove, by induction on the list,
  a lemma for each ("an `Except` fold that returns `.ok r` returns the results of each step, each of which was `.ok`"); `newRegex` is a function, so the regex is the one for the glob's regex. `RabinKarp.new pats = none ↔ pats = #[] ∨ some pattern is empty` is a small
  lemma (unfold `new`: the `guard`; the loop after it cannot fail), used with `prefix_ne_empty`/`suffix_ne_empty` (the first needle's of each table are not empty) and for the base-prefix and base-suffix and component literals (the `lit` of `Glob.basenamePrefix`,
  `basenameSuffix`, `componentLiteral` is not empty: the `if lit.isEmpty then none` of each).
- Done when: `GlobSet.new_len` and, for each of the ten strategies, both halves of the statement are proved (any formulation that P13.53 and P13.54 can use), each theorem with a guard; the four commands pass. May split into three (the seven table strategies and the two searcher-less ones; the loops in `Except`).
- Done in session 215 (one session, no split; no port change). The run: `tablesCheck` in `Tests/Glob.lean` now also checks, for each of the three sets, that the strategies listed are the populated kinds once each in Rust's order
  and that `set.len = globs.size` (17 strategies in 3 sets; suite `glob` 1,294 passed). Proved in `LeangrepProofs/Globset.lean`, each with the guard `[propext, Classical.choice, Quot.sound]`: `GlobSet.new_len`;
  `GlobSet.new_strats_literal`, `_basenameLiteral`, `_extension`, `_prefix`, `_suffix`, `_basenameSuffix`, `_basenamePrefix` (the printed shapes: `m = table`, and populated, or the searcher `RabinKarp.new`/`newSuffix` of the table's needles
  is `some rk`, gives the strategy); `_requiredExtension` (`ReqOK table m`; populated gives some `m`), `_component` (`Rel2 CompOKc cs.toList table.toList` and `RabinKarp.new (cs.map (·.1)) = some rk`; `new … = some rk` gives some `cs`),
  `_regex` (`Rel2 CompOK rs.toList table.toList`; populated gives some `rs`). **Formulation for P13.53 and P13.54**: `ReqOK T m := ∀ key, Rel2 CompOK (m.getD key #[]).toList (T.getD key #[]).toList`, with
  `Rel2` (core has no `List.Forall₂`) the pairwise relation of two lists of the same length, `CompOK a b := a.1 = b.1 ∧ newRegex b.2 = .ok a.2` and `CompOKc a b := a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ newRegex b.2.2 = .ok a.2.2`; combine with
  `fileAll_requiredExts`, `fileAll_components`, `fileAll_regexes` to read the entry `(i, re)` as `newRegex globs[i]!.regex = .ok re` (`Rel2.mono`, `rel2_map` are the helpers). The `_rk` lemmas (`fileAll_prefixes_rk`, `_suffixes_rk`, `_basePrefixes_rk`,
  `_baseSuffixes_rk`, `_components_rk`: a populated table of needles gives `∃ rk, RabinKarp.new (…) = some rk`, the needles are not empty: `prefix_ne_empty`, `suffix_ne_empty`, and the new `basenamePrefix_ne_empty`, `basenameSuffix_ne_empty`,
  `componentLiteral_ne_empty`) are what P13.53 and P13.54 need for the second halves, where the printed form asks for `RabinKarp.new … = some rk` as a hypothesis. Method: `new_tail` (`GlobSet.new globs = tail1 (fileAll globs) globs.size #[]`, by `rfl`
  after the loop `rw`) with `tail1` to `tail10` the ten stages of the `do` tail as functions (its join points; a `split` on the whole `do` is a tree of 2^10 leaves), one lemma per stage (`tail10_spec` … `tail1_spec`), `inner_loop` and
  `outer_loop` for the `forIn`s in `Except`, `rel2_mapM_array` for the `mapM`s; `new_strats` collects them (`Fin8 (fileAll globs) (P1 (fileAll globs)) set`) and each strategy theorem reads the list.

### P13.53 `[x]` What the seven table strategies return
- Depends on: P13.52, P13.5 (`prefixIds_spec`, `suffixIds_spec`), P13.45 to P13.49 (the meaning of each strategy).
- For `literal`, `basenameLiteral`, `extension`, `prefix`, `suffix`, `basenamePrefix`, `basenameSuffix` (no regex), `Strategy.matchesInto` appends to `out` the indices its table gives for the candidate. This task proves, for each, that the indices
  it returns for `Candidate.fromBytes p` are exactly the globs filed under it that match `p` (for `literal` and `suffix`, which share the glob `**/foo/bar`, by key: see below), using `*_spec` of P13.45 to P13.49 and P13.19.
- Run first (rule 3): P13.15's `setspec` line (above), the whole set against `globMatchesB`; and P13.51's table run. Nothing to add.
- No port change.
- Helper (compiled, with `sorry`): the form of the statements. `Strategy.hits` is `matchesInto` from an empty array as a list:
  ```lean
  def Strategy.hits (s : Strategy) (c : Candidate) : List Nat := (s.matchesInto c #[]).toList

  theorem Strategy.matchesInto_append (s : Strategy) (c : Candidate) (out : Array Nat) :
      s.matchesInto c out = out ++ s.matchesInto c #[] := by sorry

  theorem literal_hits (m : Std.HashMap ByteArray (Array Nat)) (c : Candidate) :
      (Strategy.literal m).hits c = (m.getD c.path #[]).toList := by sorry
  ```
  `matchesInto_append` holds for every constructor (all ten: P13.54 proves the other three), and is what lets the set's fold over the strategies be read as a concatenation (P13.55).
  Then, per strategy with its table from `fileAll` (the statement P13.56 needs, for `c = Candidate.fromBytes p` with `HasName p`), the shape `j ∈ (Strategy.K tables).hits c ↔ j < globs.size ∧ (kind-of-j-is-K ∧ GlobMatches globs[j]! p)`
  holds for `basenameLiteral` (`m = (fileAll globs).2.1`; `kind-of-j-is-K` is `∃ lit, MatchStrategy.new globs[j]! = .basenameLiteral lit`), `extension`, `prefix`, `basenamePrefix` and `basenameSuffix`, with `HasName` used by the first two only.
  **It is false for `literal` and `suffix`, as one iff each** (session 203, run: the glob `**/foo/bar` is `MatchStrategy.suffix "/foo/bar" true`, filed in both tables; path `x/foo/bar` matches and is in the `suffix` hits only, path `foo/bar`
  matches and is in the `literal` hits only), because `suffix_spec`'s right side is a disjunction and each table covers one half. State those two by key instead, and let P13.56 choose the table by the disjunct that holds:
  `j ∈ (Strategy.literal m).hits c ↔ j ∈ filedLiteral globs c.path` (`m = (fileAll globs).1`, P13.51), then for a glob `j` with strategy `.literal lit`: `j ∈ filedLiteral globs p ↔ GlobMatches globs[j]! p` (`literal_spec`), and for one with
  strategy `.suffix suf true`: `j ∈ filedLiteral globs p ↔ p = (suf.drop 1).toString.toUTF8`; and `j ∈ (Strategy.suffix lits rk).hits c ↔ ∃ suf comp, MatchStrategy.new globs[j]! = .suffix suf comp ∧ Strategy.endsWith suf.toUTF8 p = true`
  (the `suffix` table is every `.suffix` glob, `comp` or not), whose `GlobMatches` reading is `suffix_spec`'s first disjunct.
- How: `matchesInto_append` by `cases s` and `simp [Strategy.matchesInto]` plus `Array.foldl` pushing onto `out` (`Array.foldl_push` pattern: induction on the list, as P13.3's `new_eq`). `literal_hits`: `rfl`-ish after `matchesInto_append`. The extension, basename literal and literal
  strategies use `fileAll_exts` and so on, then `ext_spec`, `basenameLiteral_spec`, `literal_spec`; `suffix`: `suffixIds_spec` gives the ids in order (`filter` over `range`), `lits[id]!.2` is the glob's index by `fileAll_suffixes`; the comp-true glob is also in the
  `literal` table (`filedLiteral`), where `p = (suf.drop 1)` is found: both disjuncts of `suffix_spec` are covered by two strategies. `prefix`, `basenamePrefix`, `basenameSuffix` likewise with `prefix_spec`, `basenamePrefix_spec`, `basenameSuffix_spec`
  (`Pathutil.lastComponent c.path`).
- Done when: for each of the seven strategies the statement above is a proved theorem (names `K_hits_iff`: the iff with `GlobMatches` for five, the by-key statements for `literal` and `suffix`), each with its axiom guard; `matchesInto_append` for these seven (P13.54 completes it); the four commands pass. May split (rule 4): the three keyed tables (`literal`, `basenameLiteral`, `extension`), then the four searchers.
- Note from P13.52 (session 215): the strategy theorems `GlobSet.new_strats_*` give `m = table` and, for the searchers, `RabinKarp.new (table.map (·.1)) = some rk → strategy ∈ set`; the existence of `rk` for a populated table is
  `fileAll_prefixes_rk`, `fileAll_suffixes_rk`, `fileAll_basePrefixes_rk`, `fileAll_baseSuffixes_rk` (so `hrk` for `prefixIds_spec` is `obtain ⟨rk, hrk⟩ := fileAll_*_rk globs hT`, then `GlobSet.new_strats_* … .2 rk hrk`).
- Done in session 216 (one session, no split; no port change; the binary is unchanged, sha256 `c17cb318681e4d9d96918c5f726733b3ec33bb227666383470c07bab1d1e20f8`). The run first: P13.15's `setspec` line and P13.51/P13.52's table run, `glob: 1294 passed`; nothing added.
  Proved in `LeangrepProofs/Globset.lean` (section "P13.53"), each with a guard (`[propext, Classical.choice, Quot.sound]`; `arr_foldl_push` and `searcher_mem` print `[propext, Quot.sound]`): `Strategy.hits` as printed, `literal_hits` as printed,
  and the seven theorems `basenameLiteral_hits_iff`, `extension_hits_iff` (both `(p) (hp : HasName p) (j)`), `prefix_hits_iff`, `basenamePrefix_hits_iff`, `basenameSuffix_hits_iff` (each with `hrk : RabinKarp.new (table.map (·.1)) = some rk`,
  `newSuffix` for the suffix one, `(p) (j)`), all of the shape `j ∈ (Strategy.K table …).hits (Candidate.fromBytes p) ↔ j < globs.size ∧ (∃ lit, MatchStrategy.new globs[j]! = .K lit) ∧ GlobMatches globs[j]! p`, and the two by key:
  `literal_hits_iff : j ∈ (Strategy.literal (fileAll globs).1).hits (Candidate.fromBytes p) ↔ j < globs.size ∧ ((∃ lit, MatchStrategy.new globs[j]! = .literal lit ∧ GlobMatches globs[j]! p) ∨ (∃ suf, MatchStrategy.new globs[j]! = .suffix suf true ∧ p = (suf.drop 1).toString.toUTF8))`
  (from `literal_hits_filed : j ∈ (literal …).hits c ↔ j ∈ filedLiteral globs c.path`, `filedLiteral_literal` and `filedLiteral_suffix`, which are the printed by-key forms, each with `hj : j < globs.size` added, since for `j` past the end `globs[j]!` is the default glob),
  and `suffix_hits_iff : j ∈ (Strategy.suffix table rk).hits (Candidate.fromBytes p) ↔ j < globs.size ∧ ∃ suf comp, MatchStrategy.new globs[j]! = .suffix suf comp ∧ Strategy.endsWith suf.toUTF8 p = true` (`hrk` as above; its `GlobMatches`
  reading is `suffix_spec`'s first disjunct). **`matchesInto_append`** is seven theorems, `Strategy.matchesInto_append_literal`, `_basenameLiteral`, `_extension`, `_prefix`, `_suffix`, `_basenamePrefix`, `_basenameSuffix` (same statement, the constructor named):
  the printed one is for all ten constructors and cannot be stated for seven; **P13.54 proves `_requiredExtension`, `_component`, `_regex` and `Strategy.matchesInto_append` by `cases s` from the ten.** Helpers: `arr_foldl_push` (a `foldl` that pushes `f id` onto
  `out` is `out.toList ++ ids.toList.map f`), `searcher_mem` (a searcher's returned indices: those `e.2` of the table entries whose needle satisfies `Q`, given `∀ id, id ∈ ids.toList ↔ id < lits.size ∧ Q lits[id]!.1`), `occurs_prefix_iff`, `occurs_suffix_iff`
  (`Occurs` against `startsWith`/`endsWith`), `map_fst_getElem!`, `new_eq_basenameLiteral`, `new_eq_literal`, `new_eq_ext`, `basenameLiteral_ne_empty`, `ext_ne_empty` (the two `if …isEmpty` guards of `matchesInto` lose nothing: the literal and the extension of a glob are never empty).
  No printed statement was false, no rule 2 case. For P13.54: `Strategy.hits`, `arr_foldl_push` and `searcher_mem` are what the component scan needs (`componentInto` folds `at_` over the component starts); for P13.55: `matchesInto_append_K` gives `(strats.foldl …) = out ++ (concatenation of hits)`.

### P13.54 `[x]` What the three regex strategies return: `RegexAgrees` and the component scan
- Depends on: P13.53, P13.47 (`requiredExt_spec`), P13.19 (`componentLiteral_spec`).
- `requiredExtension`, `component` and `regex` run `isMatchRe` (the glob's regex through `Meta.Regex.isMatch`). Whether the regex decides the glob stays a tested hypothesis (A-25): `RegexAgrees`. This task proves that, given it, each strategy returns the
  matching globs filed under it, and that the filing loses no match: a glob of `requiredExtension ext` that matches has the path's extension (`requiredExt_spec`), so the table lookup by the path's extension finds it; a glob of `component lit` that matches
  has `lit` at the start of some component (`componentLiteral_spec`), where `componentInto` looks.
- Run first (rule 3): the regex link is `glob: semantics: ... 2004288 regex ...` (matchesB against each glob's regex: 0 wrong) and the set run (`setspec`: 1,584 of the 1,896 globs use the regex strategy). Add to `Tests/Glob.lean`, to `setSpecTests`, a count of the
  globs of each regex strategy in the sets (`requiredExtension`, `component`, `regex`; the strategy name as the test already prints) and require each nonzero.
- No port change (P13.50 removed `private` from `isMatchRe`).
- Definitions (compiled; paste into `LeangrepProofs/Globset.lean`, with `HasName` from P13.45 above them), exactly:
  ```lean
  /-- The link that stays tested, not proved: the glob's regex, run by the regex engine, decides
  `GlobMatches`. (Run: 0 of 25,271,140; and `Matches` against Rust's answers: 0 of 118,456.) -/
  def RegexAgrees (g : Glob) : Prop :=
    ∀ re, newRegex g.re = .ok re → ∀ p : ByteArray, re.isMatch (.new p) = true ↔ GlobMatches g p

  /-- The strategies that run a glob's regex: for these the guarantee rests on `RegexAgrees`. -/
  def UsesRegex : MatchStrategy → Prop
    | .regex | .requiredExtension _ | .component _ => True
    | _ => False
  ```
  Helper (compiled, with `sorry`): the component scan, the least obvious statement: `componentInto` pushes the glob's index when the glob's literal starts at a component start of the path and the glob's regex matches:
  ```lean
  theorem component_hits (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : RabinKarp)
      (hrk : RabinKarp.new (lits.map (·.1)) = some rk) (c : Candidate) (i : Nat) :
      i ∈ (Strategy.component lits rk).hits c ↔
        ∃ id, id < lits.size ∧ lits[id]!.2.1 = i ∧ lits[id]!.2.2.isMatch (.new c.path) = true ∧
          ∃ s, s ≤ c.path.size ∧ (s = 0 ∨ c.path[s - 1]! = 47) ∧
            Strategy.startsWith lits[id]!.1 (c.path.extract s c.path.size) = true := by sorry
  ```
  (`hrk` is what `prefixIds_spec` needs; `Strategy.hits` is P13.53's.)
- How: `componentInto` is `(List.range p.size).foldl (init := at_ 0 out) ...` where `at_ s` folds `rk.prefixIds (p.extract s p.size)` pushing `lits[id]!.2.1` when `isMatchRe lits[id]!.2.2 c`; prove, by induction on the range as P13.51, that the output is `out ++` the
  concatenation over the component starts `s` (`s = 0`, or `s = j + 1` with `p[j]! = 47`), each given by `prefixIds_spec` (the ids whose literal is a prefix of `p.extract s p.size`) filtered by the regex. `isMatchRe re c` is `re.isMatch (.new c.path)`; with `RegexAgrees` for the glob of that
  `id` (its `newRegex g.re = .ok re` is `P13.52`'s fact) it is `GlobMatches g p`. The converse direction of the filing (a matching `component` glob is found): `componentLiteral_spec`. The `requiredExtension` strategy: `m.getD c.ext #[]` holds the globs whose required extension is `c.ext`;
  a matching glob has `c.ext = ext.toUTF8` by `requiredExt_spec` (needs `HasName p`: that is why `hp` is in P13.56). `regex`: `rs.foldl` pushes `i` when `isMatchRe`. Also `matchesInto_append` for these three.
- Done when: `RegexAgrees` and `UsesRegex` are defined as printed; for each of the three strategies a theorem of the same shape as P13.53's (`K_hits_iff`, under `RegexAgrees` of the globs filed there) is proved with its guard; `Strategy.matchesInto_append` is proved for all
  ten constructors; the four commands pass. May split: `regex`, `requiredExtension`, then `component`.
- Note from P13.52 (session 215): the compiled strategies of the set carry their regexes as `ReqOK` (for `requiredExtension`), `Rel2 CompOKc cs.toList table.toList` (for `component`) and `Rel2 CompOK rs.toList table.toList` (for `regex`); read with
  `fileAll_requiredExts`, `fileAll_components`, `fileAll_regexes`, the entry `(i, re)` has `newRegex globs[i]!.regex = .ok re`. `hrk` for `component_hits` is `GlobSet.new_strats_component`'s second component (`RabinKarp.new (cs.map (·.1)) = some rk`).
- Done in session 217 (one session, no split; no port change; the binary is unchanged, sha256 `c17cb318681e4d9d96918c5f726733b3ec33bb227666383470c07bab1d1e20f8`). The run first: `setSpecTests` (`Tests/Glob.lean`) now counts the globs of each regex strategy and
  requires each nonzero: `glob: setspec: 3 sets, 1896 globs (1584 of the regex strategy, 93 requiredExtension, 2 component, 9 strategies in all) ...`; suite `glob` 1,295 passed (one check more).
  Proved in `LeangrepProofs/Globset.lean` (section "P13.54"), each with a guard `[propext, Classical.choice, Quot.sound]`: `RegexAgrees` and `UsesRegex` as printed; `component_hits` as printed (`hrk`, `c`, `i`);
  `regex_hits_iff`, `requiredExtension_hits_iff` (with `HasName p`), `component_hits_iff`, of P13.53's shape `j ∈ (Strategy.K …).hits (Candidate.fromBytes p) ↔ j < globs.size ∧ (kind of j is K) ∧ GlobMatches globs[j]! p`, where the
  strategy's own table is given as the `ReqOK (fileAll globs).2.2.2.2.2.1 m` / `Rel2 CompOKc cs.toList (fileAll globs).2.2.2.2.2.2.2.2.1.toList` (+ `hrk`) / `Rel2 CompOK rs.toList (fileAll globs).2.2.2.2.2.2.2.2.2.toList` that
  `GlobSet.new_strats_*` gives, and `RegexAgrees` is the hypothesis `hag : ∀ j, j < globs.size → (kind of j is K) → RegexAgrees globs[j]!`. `Strategy.matchesInto_append_requiredExtension`, `_component`, `_regex`, and the printed
  `Strategy.matchesInto_append` for all ten constructors (`cases s`, each constructor by its `_K`). Helpers: `rel2_mem_left`, `rel2_mem_right` (a related entry of either list has a partner), `arr_foldl_cond` (a `foldl` that pushes `f e`
  when `P e`), `new_eq_requiredExtension`, `requiredExt_ne_empty`, `regex_hits`, `requiredExtension_hits`, `compAt`, `compAll` (the scan's output as a list), `fold_range_at` (the outer `foldl` over `List.range`), `componentInto_toList`,
  `map_fst3_getElem!`, `compAt_mem`. For P13.55: `Strategy.matchesInto_append` is what reads the set's fold as a concatenation; P13.56 reads `hag` from the set's globs (`UsesRegex (MatchStrategy.new g) → RegexAgrees g` is its hypothesis `hre`).

### P13.55 `[x]` The sort and the repeats in `matchesCandidate` (Q-29 answered yes: A-28, DECISIONS.md PR-19; the last port change)
- Depends on: P13.53, P13.54 (`matchesInto_append`). The user answered Q-29 yes in session 212 (A-28), on a condition: "as long as it doesn't mess with performance", and "Do the matchesCandidate change last"; so this task runs after P13.54 and nothing waits for the user. If the benchmark gate below fails, undo the swap and drop this task and P13.56 as PR-19's option C says (the set's theorem stays tested: suite `glob`, `setspec`); do not take option D without a new proposal.
- `GlobSet.matchesCandidate` is `(strats.foldl (fun out s => s.matchesInto path out) #[]).qsort (· < ·)` and then drops a repeat of the previous element. Core has no lemma about `Array.qsort`; `Array.mergeSort` has `Array.mergeSort_perm` and `Array.pairwise_mergeSort`.
  This task makes the swap PR-19 proposes (one word) and proves what the two lines return.
- Run first (rule 3): P13.15's `setspec` line, and the gate numbers of PR-19 (`bench-pr19.txt`). Nothing to add.
- Port change (rule 7 and A-28; the gate is the user's, "Benchmark gate (the user's, A-28)" below, which **replaces for this task only** the seven-case gate and best-of-five rule that PR-19 and rule 7 name). In `GlobSet.matchesCandidate` (compiled; the scratch binary of
  session 203 built, passed `lake test -- glob` and `-- gitignore`, and timed as PR-19 says):
  ```lean
    let all := (self.strats.foldl (init := #[]) fun out s => s.matchesInto path out).mergeSort (· ≤ ·)
  ```
  in place of the `qsort` line, and nothing else. Update the comment of `Leangrep/Globset.lean`'s header if it names the sort.
- **Benchmark gate (the user's, A-28).** The same as P13.33's "Benchmark gate (the user's, A-27)", steps 1 to 5, with `mean_table.py ... qsort mergeSort`: copy the binary before editing
  under `Leangrep/` (`cp .lake/build/bin/leangrep <scratchpad>/leangrep-base`; the base is the tree with P13.54 committed); base, then new, each `scripts/bench.sh -g -n 5 -t 300` over **every
  case** (no case names), one after the other, `uptime` before each; compare the **means**; every case `ok` in both files; **no case more than 8% slower on the mean**, and for a case over 8% on the first pair, rule 7's three paired batches
  (new, base, base, new, new, base; compare the means of their means), still over 8% means undo the swap and take option C. **The whole table** (every case with rg and GNU grep in the
  two locales, leangrep before and after, the change, leangrep against rg and grep-U, the geometric means) is pasted into PROGRESS.md and **shown to the user in the session's last message**;
  `mean_table.py` is outside the repository (name it so). Record every run's `uptime`, and the base and new sha256.
- Helper (compiled against the swapped code, with `sorry`):
  ```lean
  theorem GlobSet.matchesCandidate_mem (set : GlobSet) (c : Candidate) (hne : set.isEmpty = false) (i : Nat) :
      i ∈ (set.matchesCandidate c).toList ↔ ∃ s ∈ set.strats.toList, i ∈ s.hits c := by sorry

  theorem GlobSet.matchesCandidate_sorted (set : GlobSet) (c : Candidate) :
      (set.matchesCandidate c).toList.Pairwise (· < ·) := by sorry
  ```
- How: (1) the fold over `strats` is the concatenation of the `hits` (P13.53/P13.54's `matchesInto_append`, induction on `strats.toList` via `Array.foldl_toList`). (2) `Array.mergeSort_perm` gives the members of the sorted array; `Array.pairwise_mergeSort`
  (hypotheses `le` total and transitive for `fun a b => decide (a ≤ b)`: `Nat.le_total`, `Nat.le_trans`) gives `Pairwise (· ≤ ·)`. (3) The dedup `all.foldl (init := #[]) fun out i => if out.back? == some i then out else out.push i` on a list that is `Pairwise (· ≤ ·)`:
  by induction on the list with the invariant "`out` is `Pairwise (· < ·)`, its last element is the largest so far, and its members are the members of the prefix": the result has the same members and is `Pairwise (· < ·)`. (`Option` `BEq` on `Nat`:
  `beq_iff_eq`, `Option.some.injEq`.)
- Done when: the two helper theorems (or what P13.56 needs from them) are proved with guards; `matchesCandidate` sorts with `mergeSort`; the four commands and the gate pass (record base and new sha256 and both tables).
- Gate met on the coordinator's ABBA re-measurement (session 218, continued): no case over 8% on the mean of 10 runs; table in PROGRESS.md.

### P13.56 `[x]` `GlobSet.matchesCandidate_spec`: a glob set returns exactly the globs that match, ascending, each once
- Depends on: P13.52, P13.53, P13.54, P13.55 (Q-29 was answered yes, A-28; if P13.55's gate fails and option C is taken, this task is dropped with it).
- The primary theorem of the glob half, P13.15's statement, exactly. The hypothesis `hre` is `RegexAgrees` for the globs whose strategy runs a regex; the path has a file name (`HasName`: P13.45). For the three strategies P13.20 added
  (`basenamePrefix`, `basenameSuffix`, `component`), P13.19 proved what they mean; P13.53 and P13.54 say what each returns, and this task joins them.
- Run first (rule 3): the `setspec` line of suite `glob` (session 203): `glob: setspec: 3 sets, 1896 globs (1584 of the regex strategy, 9 strategies in all), 1038 (set, path) pairs, 42129 (glob, path) matches, 0 wrong`: exactly the conclusion, on
  the paths with a file name, for globs that `RegexAgrees` already covers (`glob: semantics: ... 2004288 regex ... 0 wrong`). Nothing to add.
- No port change.
- Statement: P13.15's, exactly:
  ```lean
  /-- **Primary.** A glob set returns exactly the indices of the globs that match, ascending, each
  once: given that the regex agrees for the globs a regex decides. -/
  theorem GlobSet.matchesCandidate_spec (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hre : ∀ i, i < globs.size → UsesRegex (MatchStrategy.new globs[i]!) → RegexAgrees globs[i]!)
      (p : ByteArray) (hp : HasName p) :
      (∀ i, i ∈ (set.matchesCandidate (Candidate.fromBytes p)).toList ↔ i < globs.size ∧ GlobMatches globs[i]! p) ∧
      (set.matchesCandidate (Candidate.fromBytes p)).toList.Pairwise (· < ·) := by sorry
  ```
- How: `globs` empty: `GlobSet.new` returns `empty`, `matchesCandidate` is `#[]`, and `i < 0` is false. Otherwise `matchesCandidate_mem` and `matchesCandidate_sorted` (P13.55); the membership is
  `∃ s ∈ strats, i ∈ s.hits c`; by `new_strats_*` (P13.52) each strategy of the set is one of the ten with its table, and by P13.53/P13.54 `i ∈ s.hits c` is `i < globs.size ∧ kind ∧ GlobMatches`. For `→`: any `s` gives `i < globs.size ∧ GlobMatches`.
  For `←`: given `i < globs.size` and `GlobMatches globs[i]! p`, the glob has one `MatchStrategy.new globs[i]!`, and `fileAll_*` filed `i` in that kind's table; that table is non-empty so the strategy is in the set (`new_strats_*`); its `hits` has `i`
  (`K_hits_iff`; for the regex kinds `hre i` supplies `RegexAgrees`). A glob of `.suffix suf comp` is the one case with two tables, and neither alone gives `i` (P13.53): `suffix_spec` gives `endsWith suf p ∨ (comp ∧ p = (suf.drop 1))`;
  in the first case the `suffix` strategy has `i`, in the second the `literal` strategy has it (by key: the glob is in `filedLiteral globs p`). So for that kind split on the disjunct. All ten cases are otherwise the same shape: write a lemma `mem_of_kind` per kind and `cases (MatchStrategy.new globs[i]!)`.
- Done when: `GlobSet.matchesCandidate_spec` is proved as printed, with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass; nothing under `Leangrep/` changes in this task.

### P13.16 `[x]` Interval sets and UTF-8 sequences: the first lemmas, and the tasks after it
- Depends on: P13.2.
- PR-14 candidate 7, Phase 13's original list, restated by PR-15 (A-25) after the statements
  first printed here were run. Interval sets (`Leangrep/RegexSyntax/Hir/Interval.lean`) are under
  every character class, and `GrepRegex.stripFromMatchAscii` calls `difference` for every
  search; UTF-8 sequences (`Leangrep/RegexSyntax/Utf8.lean`) are how a Unicode class becomes
  byte ranges in the NFA. Neither moves a benchmark.
- What the run found, and the statements below carry:
  - **Three statements of the first text were false.** `IntervalSet.new #[⟨5, 3⟩]` returns the
    range as given (`isCanonical` is vacuous on one range), so `new` needs `start ≤ end` in every
    range; `ClassBytesRange.new` and `ClassUnicodeRange.new` give that. And negation of a set of
    scalar values is not the complement when a range ends at U+D7FF and the next starts at
    U+E000: `isContiguous` compares `u32` values and does not merge the two, and `negate` then
    builds the range `D7FF..E000` between them. **rg 15.2.0 does the same, and the port keeps
    it** (A-25, Q-23): `[^\x{D7FF}\x{E000}]` matches both characters. `memU_negate` says
    exactly that.
  - `negate` needs the canonical form (sorted, disjoint, no two ranges adjacent); `intersect`
    and `difference` need only sorted and disjoint ranges; `union`, `push` and `caseFoldSimple`
    only ordered bounds. `intersect` and `difference` stay right on the non-canonical results
    of a negation across the gap, which is the path of `stripFromMatchAscii`.
  - The forward NFA compiler depends on the order of the sequences: Rust's `Utf8Compiler::add`
    asserts it, the port dropped the assert, and `addSuffix` would read `ranges[0]!` of an empty
    slice. `classSequences_ordered` is that assert as a theorem; its hypothesis `SortedU` is
    what the interval-set theorems supply (it fails for 3,320 of 6,000 unsorted classes).
- Interval sets, in `LeangrepProofs/RegexSyntax/Hir/Interval.lean` (`namespace
  Leangrep.RegexSyntax.Hir`). The classes `Interval` and `Bound` carry no laws, so the statements
  are for the two range types the port has. These elaborate; session 159 ran each on 20,000
  fixed-seed sets (0 failures; all 256 bytes, or scalar values around every bound and the gap):
  ```lean
  def MemB (rs : Array ClassBytesRange) (x : UInt8) : Prop := ∃ r, r ∈ rs.toList ∧ r.start ≤ x ∧ x ≤ r.end
  def MemU (rs : Array ClassUnicodeRange) (x : Char) : Prop := ∃ r, r ∈ rs.toList ∧ r.start ≤ x ∧ x ≤ r.end

  /-- Every range has its bounds in order. `ClassBytesRange.new` gives this; a structure literal need not. -/
  def ValidB (rs : Array ClassBytesRange) : Prop := ∀ r, r ∈ rs.toList → r.start ≤ r.end
  /-- Sorted and disjoint (adjacent ranges allowed). -/
  def SortedB (rs : Array ClassBytesRange) : Prop :=
    ValidB rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
  /-- Rust's canonical form: sorted, disjoint, and no two ranges adjacent. -/
  def CanonB (rs : Array ClassBytesRange) : Prop :=
    ValidB rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat

  def ValidU (rs : Array ClassUnicodeRange) : Prop := ∀ r, r ∈ rs.toList → r.start ≤ r.end
  def SortedU (rs : Array ClassUnicodeRange) : Prop :=
    ValidU rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end < rs[k + 1]!.start
  /-- Canonical as Rust means it: not adjacent as `u32`s. `..D7FF` and `E000..` are adjacent scalar
  values but not adjacent `u32`s, so they stay two ranges. -/
  def CanonU (rs : Array ClassUnicodeRange) : Prop :=
    ValidU rs ∧ ∀ k, k + 1 < rs.size → rs[k]!.end.toNat + 1 < rs[k + 1]!.start.toNat
  /-- A range ending at U+D7FF directly followed by one starting at U+E000. -/
  def GapPair (rs : Array ClassUnicodeRange) : Prop :=
    ∃ k, k + 1 < rs.size ∧ rs[k]!.end.toNat = 0xD7FF ∧ rs[k + 1]!.start.toNat = 0xE000

  -- bytes: construction
  theorem canonB_new (rs : Array ClassBytesRange) (h : ValidB rs) : CanonB (IntervalSet.new rs).ranges := by sorry
  theorem memB_new (rs : Array ClassBytesRange) (h : ValidB rs) (x : UInt8) :
      MemB (IntervalSet.new rs).ranges x ↔ MemB rs x := by sorry
  /-- The canonical form is unique: this is what turns "same members" into "same array". -/
  theorem canonB_ext (a b : Array ClassBytesRange) (ha : CanonB a) (hb : CanonB b)
      (h : ∀ x, MemB a x ↔ MemB b x) : a = b := by sorry

  -- bytes: the operations (run: 0 of 20,000 failures each, on canonical inputs)
  theorem memB_union (a b : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hb : ValidB b.ranges) (x : UInt8) :
      MemB (a.union b).ranges x ↔ MemB a.ranges x ∨ MemB b.ranges x := by sorry
  theorem canonB_union (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.union b).ranges := by sorry
  theorem memB_intersect (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
      MemB (a.intersect b).ranges x ↔ MemB a.ranges x ∧ MemB b.ranges x := by sorry
  theorem canonB_intersect (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.intersect b).ranges := by sorry
  theorem memB_difference (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
      MemB (a.difference b).ranges x ↔ MemB a.ranges x ∧ ¬ MemB b.ranges x := by sorry
  theorem canonB_difference (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.difference b).ranges := by sorry
  /-- Needs the canonical form, not only sortedness: on `[96,96],[97,200]` the result holds 96 and 97 (run). -/
  theorem memB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (x : UInt8) :
      MemB a.negate.ranges x ↔ ¬ MemB a.ranges x := by sorry
  theorem canonB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) : CanonB a.negate.ranges := by sorry
  theorem memB_push (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (r : ClassBytesRange) (hr : r.start ≤ r.end)
      (x : UInt8) : MemB (a.push r).ranges x ↔ MemB a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end) := by sorry

  /-- The other ASCII case of a letter. -/
  def swapCase (x : UInt8) : Option UInt8 :=
    if 65 ≤ x ∧ x ≤ 90 then some (x + 32) else if 97 ≤ x ∧ x ≤ 122 then some (x - 32) else none
  /-- What `folded = true` promises: the set is closed under ASCII case. -/
  def FoldedOk (s : IntervalSet ClassBytesRange) : Prop :=
    s.folded = true → ∀ x y, MemB s.ranges x → swapCase x = some y → MemB s.ranges y
  theorem memB_caseFoldSimple (a : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hf : FoldedOk a) (x : UInt8) :
      MemB (a.caseFoldSimple ClassBytesRange.caseFoldSimple).ranges x ↔
        MemB a.ranges x ∨ ∃ y, swapCase x = some y ∧ MemB a.ranges y := by sorry

  -- scalar values: as for bytes, except negation
  theorem memU_difference (a b : IntervalSet ClassUnicodeRange) (ha : SortedU a.ranges) (hb : SortedU b.ranges) (x : Char) :
      MemU (a.difference b).ranges x ↔ MemU a.ranges x ∧ ¬ MemU b.ranges x := by sorry
  /-- **What the code does** (run: 0 of 20,000 failures). rg 15.2.0 does the same:
  `[^\x{D7FF}\x{E000}]` matches U+D7FF and U+E000. -/
  theorem memU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (x : Char) :
      MemU a.negate.ranges x ↔
        ¬ MemU a.ranges x ∨ (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000)) := by sorry
  /-- Negation is complement exactly when no range ends at U+D7FF with the next starting at U+E000. -/
  theorem memU_negate_of_no_gapPair (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hg : ¬ GapPair a.ranges)
      (x : Char) : MemU a.negate.ranges x ↔ ¬ MemU a.ranges x := by sorry
  /-- With the pair, the result is sorted and disjoint but not always canonical (run: 31 of 20,000). -/
  theorem sortedU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) : SortedU a.negate.ranges := by sorry
  ```
- UTF-8 sequences, in `LeangrepProofs/RegexSyntax/Utf8.lean` (`namespace
  Leangrep.RegexSyntax.Utf8`, `open Leangrep.RegexSyntax.Hir`). These elaborate; run on 4,620
  ranges around every encoding-length border and the gap (0 of 1,496,848 scalar values, 0 of
  402,235 corner byte strings, 0 of 18,000 sorted classes for the order):
  ```lean
  /-- The UTF-8 encoding of a scalar value. -/
  def enc (c : Char) : ByteArray := ⟨(String.utf8EncodeChar c).toArray⟩

  /-- The sequence accepts exactly these bytes (`Utf8Sequence.matches` alone tests a prefix). -/
  def Accepts (s : Utf8Sequence) (b : ByteArray) : Prop := s.len = b.size ∧ s.matches b = true

  /-- Both directions: the sequences of a range accept exactly the encodings of its scalar values. -/
  theorem toArray_accepts_iff (lo hi : Char) (b : ByteArray) :
      (∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ Accepts s b) ↔
        ∃ c : Char, lo ≤ c ∧ c ≤ hi ∧ b = enc c := by sorry

  /-- What `Utf8Compiler.add` needs of `t` added after `p`: they share `k` equal leading ranges, `k`
  is inside both, and `t`'s range at `k` lies wholly after `p`'s. Rust asserts `k < t.len`; the port
  dropped the assert and reads `ranges[0]!` of an empty slice when it fails. -/
  def Step (p t : Utf8Sequence) : Prop :=
    ∃ k, k < p.len ∧ k < t.len ∧ (∀ j, j < k → p.asSlice[j]! = t.asSlice[j]!) ∧
      p.asSlice[k]!.end < t.asSlice[k]!.start

  def Ordered (ss : Array Utf8Sequence) : Prop := ∀ i, i + 1 < ss.size → Step ss[i]! ss[i + 1]!

  theorem toArray_ordered (lo hi : Char) : Ordered (Utf8Sequences.new lo hi).toArray := by sorry

  /-- The sequences `cUnicodeClass` feeds the forward compiler, in its order. -/
  def classSequences (rs : Array ClassUnicodeRange) : Array Utf8Sequence :=
    rs.foldl (init := #[]) fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray

  /-- Sorted and disjoint class ranges are enough (run: canonical, adjacent, and the results of
  `negate` with the D7FF|E000 pair). Unsorted or overlapping ranges are not (3,320 of 6,000 fail). -/
  theorem classSequences_ordered (rs : Array ClassUnicodeRange) (h : SortedU rs) : Ordered (classSequences rs) := by sorry

  /-- The half `GrepRegex.nonMatchingBytes` needs: every byte of a member's encoding lies in a
  range of a sequence, so removing all ranges removes every byte a match can hold. -/
  theorem byte_covered (lo hi c : Char) (h1 : lo ≤ c) (h2 : c ≤ hi) (b : UInt8) (hb : b ∈ String.utf8EncodeChar c) :
      ∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ ∃ r, r ∈ s.asSlice.toList ∧ r.start ≤ b ∧ b ≤ r.end := by sorry
  ```
- `bv_decide` (rule 5's exception, A-25): the UTF-8 proofs need facts about masks, such as
  `(x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F) → x ≤ y → (x ||| 0x3F) < y` for `x y : UInt32`, which
  `bv_decide` proves in one line and `omega`, `bv_omega` and `grind` do not. Put every such
  lemma in `LeangrepProofs/BitMask.lean` (`import Std.Tactic.BVDecide`, `namespace
  Leangrep.Proofs.BitMask`), nowhere else, and list each one in P13.21.
- Do:
  1. **Pin rg's negation.** Create `testdata/diff/classes.sh` with exactly this content:
     ```sh
     # Phase 13 (P13.16, DECISIONS.md A-25): rg 15.2.0 negates a Unicode class wrongly when one of its
     # ranges ends at U+D7FF and the next starts at U+E000: the two characters are in the class and in
     # its negation. The port keeps rg's behaviour; these cases pin it, so that a "fix" on either side
     # shows here. The oracle is rg: no expected output is written here (TESTING.md).

     scratch
     filef in.txt 'a\n\xed\x9f\xbf\n\xee\x80\x80\nz\n\xed\x9f\xbe\n\xee\x80\x81\n'

     # The two characters alone, and with their neighbours: lines 2 and 3 match the class and its negation.
     t -n '[\x{D7FF}\x{E000}]' in.txt
     t -n '[^\x{D7FF}\x{E000}]' in.txt
     t -c '[^\x{0}-\x{D7FF}\x{E000}-\x{10FFFF}]' in.txt
     t -n '[^\x{D7FE}-\x{D7FF}\x{E000}-\x{E001}]' in.txt
     # Through properties: U+D7FF is unassigned, U+E000 is private use.
     t -n '[^\p{Cn}\p{Co}]' in.txt
     t -n '[\p{Cn}\p{Co}]' in.txt
     # A class meets its own negation.
     t -n '[\x{D7FF}\x{E000}&&[^\x{D7FF}\x{E000}]]' in.txt
     # Controls, where negation is the complement: one range across the gap, bytes, and one side only.
     t -n '\P{C}' in.txt
     t -n '[^\x{D000}-\x{F000}]' in.txt
     t -n '[^\x{D7FF}]' in.txt
     t -n '[^\x{E000}]' in.txt
     t -c '(?-u:[^\x00-\x7f\x80-\xff])' in.txt
     t -o -n '[^\x{D7FF}\x{E000}a]' in.txt
     ```
     `scripts/difftest.sh testdata/diff/classes.sh` must print `difftest: 13 passed, 0 failed`.
     Add `classes.sh` to TESTING.md's list of case files.
  2. **Run the statements** (rule 3). Suite `syntax-interval`: sets of one to four ranges from
     a fixed seed, bounds drawn from values that make ranges overlap, touch and nest; for bytes
     every operation above, membership of all 256 bytes on both sides of each `↔`, and the
     `Canon` and `Sorted` conclusions; for scalar values the same on values around each bound,
     with a range ending at U+D7FF and one starting at U+E000 planted in a quarter of the sets,
     `memU_negate` in its exact form, and `intersect` and `difference` with a negated set as
     either argument. Suite `syntax-utf8`: `toArray_accepts_iff` on scalar values and on the
     corner bytes of every sequence, `toArray_ordered`, and `classSequences_ordered` on canonical
     classes and on negated ones, for ranges around `0x7F`/`0x80`, `0x7FF`/`0x800`,
     `0xFFFF`/`0x10000` and the gap, and a few with `lo > hi` (no sequence). Record the counts.
     Session 159's programs are `interval/IntervalCheck.lean` and `utf8/Utf8Check.lean`, outside
     the repository (`/home/semar/.cache/leangrep-baselines/phase13-four/`), with their generators
     and value lists; if they are gone, the description above is enough.
  3. Port change (rule 7; gate `start_unicode start_unicode_casei start_literal`): remove
     `private` from `Interval.lo`, `Interval.hi`, `isCanonical` and `canonicalize`.
  4. Prove the lemmas about one pair of ranges that the set proofs need (`Interval.create`,
     `isContiguous`, `intersect`, `difference` for `ClassBytesRange`: no loop; unfold to
     `UInt8` comparisons and use `omega`), then `memB_negate` (`negate` is three pushes and one
     `for` over `[1:rs.size]` with no `break`: the fold pattern), then `memU_negate`.
  5. Create `LeangrepProofs/BitMask.lean` with the lemma above, and extend `scripts/lint.sh`:
     the word `bv_decide` in a file of `LeangrepProofs` other than `BitMask.lean` is an error.
  6. Write the tasks for the rest, each with its statements from the two blocks above: `new`
     (through `canonicalize`: `Array.qsort` has no lemmas, see P13.15), `union`, `intersect`,
     `difference` (a loop inside a loop with three `break`s and a `continue`: the hardest),
     `push`, `caseFoldSimple`, `canonB_ext`, the `Char` twins; `Utf8Sequences.next` made total
     (its measure: over the stack, `4 * size - 1` for a range with `start ≤ end` and 1 for one
     without), `toArray_ordered`, `toArray_accepts_iff`, `classSequences_ordered`, `byte_covered`.
- Done when: `classes.sh` passes; the runs are in the two suites and pass, with the counts in
  PROGRESS.md; `memB_negate` and `memU_negate` are proved as printed, each with its guard, or
  rule 2 was followed; `BitMask.lean` and its lint rule exist; the following tasks are written
  here, and P13.21's list is filled in.

### P13.33 `[x]` `canonicalize` and `new`: canonical, and the members of the input (the port change: `mergeSort`; Q-28 answered yes: A-27)
- Depends on: P13.16 (`LeangrepProofs/RegexSyntax/Hir/Interval.lean`: the printed definitions, `memB_iff`, `validB_iff`,
  `canonB_lt`, `isContiguous_B`, `isIntersectionEmpty_B`, `create_B`, `union_B_none`, the `LawfulBEq` instances, and the
  `U` forms `memU_iff`, `validU_iff`, `canonU_lt`, `create_U`, `char_le_iff`; the port's `Interval.lo`, `Interval.hi`,
  `IntervalSet.isCanonical` and `IntervalSet.canonicalize` have been public since P13.16). Nothing waits for the user.
- The user's answer (session 195, DECISIONS.md A-27; Q-28): "lets swap to mergeSort, but make sure to run the full benchmark
  suite before and after the change for 5 times. Take the mean value of those 5 times and not the best or worse one this time. Make
  sure to display the full table afterwards so we can compare both approaches while also seeing how far off we currently are from
  ripgrep/grep". PR-18 option A is accepted, so the swap below is authorised (rule 7 does not list it). The benchmark gate under
  "Benchmark gate (the user's)" below replaces rule 7's best-of-five wording **for this task only**; rule 7 is unchanged for other tasks.
- Written in session 184 (P13.16). `canonicalize` (sort by `(lo, hi)`, then merge contiguous neighbours with
  `Interval.union`) is what `new`, `union` and `caseFoldSimple` all end in, so its two lemmas come first; `canonB_new`
  and `memB_new` are P13.16's printed statements, and the other four are their scalar-value twins. `CanonU` is canonical
  as `u32`s: a range ending at U+D7FF and one starting at U+E000 stay two ranges, so nothing changes in the proofs
  except `Char` for `UInt8` (`char_le_iff` turns `Char` comparisons into `toNat` ones, `char_valid` gives the gap).
- Run first (rule 3): suite `syntax-interval` (`Tests/SyntaxInterval.lean`, section "The statements of PLAN.md P13.16, run",
  in the suite since session 184) runs each printed hypothesis and conclusion on the same definitions. Check that
  `lake test -- syntax-interval` prints, with 0 failures each (bytes: 2,000 sets; scalar values: 1,500):
  `[bytes] canonB_canonicalize: 2000 runs`, `memB_canonicalize: 2000 runs`, `canonB_new: 2000 runs`, `memB_new: 2000 runs`,
  `[scalar values] canonU_canonicalize: 1500 runs`, `memU_canonicalize: 1500 runs`, `memU_new: 1500 runs`,
  `canonU_new: 1500 runs`, and `syntax-interval: 7166 passed, 0 failed, 0 skipped`. Nothing to add.
- Statements, exactly (`namespace Leangrep.RegexSyntax.Hir`, after `memU_negate_of_no_gapPair` in the file; they
  elaborate, with `sorry`, against the tree of session 184: `Stmts.lean` in
  `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.16/`):
  ```lean
  theorem canonB_canonicalize (rs : Array ClassBytesRange) (h : ValidB rs) :
      CanonB (IntervalSet.canonicalize rs) := by sorry

  theorem memB_canonicalize (rs : Array ClassBytesRange) (h : ValidB rs) (x : UInt8) :
      MemB (IntervalSet.canonicalize rs) x ↔ MemB rs x := by sorry

  theorem canonB_new (rs : Array ClassBytesRange) (h : ValidB rs) : CanonB (IntervalSet.new rs).ranges := by sorry

  theorem memB_new (rs : Array ClassBytesRange) (h : ValidB rs) (x : UInt8) :
      MemB (IntervalSet.new rs).ranges x ↔ MemB rs x := by sorry

  theorem canonU_canonicalize (rs : Array ClassUnicodeRange) (h : ValidU rs) :
      CanonU (IntervalSet.canonicalize rs) := by sorry

  theorem memU_canonicalize (rs : Array ClassUnicodeRange) (h : ValidU rs) (x : Char) :
      MemU (IntervalSet.canonicalize rs) x ↔ MemU rs x := by sorry

  theorem canonU_new (rs : Array ClassUnicodeRange) (h : ValidU rs) : CanonU (IntervalSet.new rs).ranges := by sorry

  theorem memU_new (rs : Array ClassUnicodeRange) (h : ValidU rs) (x : Char) :
      MemU (IntervalSet.new rs).ranges x ↔ MemU rs x := by sorry
  ```
- The port change (PR-18, option A, accepted as A-27; rule 7 does not list it, the user's answer authorises it), one line, and why: `Array.qsort` has no lemma in core (no permutation lemma, no sortedness
  lemma), `Array.mergeSort` has `Array.mergeSort_perm` and `Array.pairwise_mergeSort` (the second wants `le` transitive
  and total). `Interval.lt` is strict, so the comparator is `fun a b => !Interval.lt b a`. In
  `Leangrep/RegexSyntax/Hir/Interval.lean`, in `canonicalize`, replace `(ranges.qsort Interval.lt).foldl (init := #[]) fun out r =>`
  by

  ```lean
      (ranges.mergeSort fun a b => !Interval.lt b a).foldl (init := #[]) fun out r =>
  ```
  (the `foldl`'s body is unchanged). Equal results: ranges of equal `(lo, hi)` are equal values for both range types, so
  the two sorts give the same array, and `canonicalize` against a copy with `mergeSort` agreed on 40,000 random sets of up
  to 6 ranges of each type, 0 differences (`Canon.lean` in the evidence directory; it compiles). Gate: see "Benchmark gate (the user's)"
  below (it replaces the three-case gate of rule 7 that PR-18 named; `canonicalize` runs when a class is built, which is the cost of
  `start_unicode start_unicode_casei start_literal`, and the user wants every case).
- **Benchmark gate (the user's, A-27).** Measured on the **mean** of five runs, over **every case** of `scripts/bench.sh` (47 today),
  with GNU grep beside rg. Steps, in this order, on a quiet machine, one run of the whole suite after the other:
  1. Before editing anything under `Leangrep/`, copy the binary: `cp .lake/build/bin/leangrep <scratchpad>/leangrep-base`. (If the
     tree has changed since the binary was built, run `lake build` first.)
  2. Base: `uptime`, then `LEANGREP=<scratchpad>/leangrep-base scripts/bench.sh -g -n 5 -t 300 > <scratchpad>/BASE.txt`
     (no case names: all of them).
  3. After the swap and the four commands: `uptime`, then `scripts/bench.sh -g -n 5 -t 300 > <scratchpad>/NEW.txt`.
  4. `python3 -I /home/semar/.cache/leangrep-baselines/phase13-orca/mean_table.py <scratchpad>/BASE.txt <scratchpad>/NEW.txt qsort mergeSort`
     prints the table of means: every case with rg, GNU grep in the two locales (grep-U is the like-for-like column, TESTING.md
     section 6), leangrep before and after, the change, and leangrep against rg and grep-U, and the geometric means. It is a tool
     outside the repository (it parses the run lists `bench.sh` prints under each case; it is not a dependency and not
     committed): name it so in PROGRESS.md and paste its output, **the whole table**, into PROGRESS.md, and show the whole table to
     the user in the session's last message.
  5. The gate: every case `ok` in both files, and **no case more than 8% slower on the mean**. For a case that is, run rule 7's three
     paired batches for that case (new, base, base, new, new, base; five runs each) and compare the means of their means
     (not the bests); still over 8% means not done: find the cause or undo the swap. Record every run's `uptime` and the paired
     batches in PROGRESS.md.
- How (a plan, not a tried proof; the fold pattern of "Proof patterns" does not apply to the sort; the sort is handled by the two lemmas above):
  1. `isCanonical` for valid ranges. `isCanonical rs = true` is `(List.range (rs.size - 1)).all fun k => lt rs[k]! rs[k + 1]!
     && !isContiguous rs[k]! rs[k + 1]!`. For bytes `isContiguous_B` gives `max starts ≤ min ends + 1` on `toNat`s; with
     `lt` (so `lo a ≤ lo b`) and `ValidB`, "not contiguous" is `a.end + 1 < b.start`. So `isCanonical rs = true` and
     `ValidB rs` give `CanonB rs`: the first branch of `canonicalize` (`if isCanonical ranges then ranges`), for both
     lemmas (members unchanged: `rfl`). Prove it as a helper (`canonB_of_isCanonical`).
  2. The second branch. `sorted := ranges.mergeSort le`: `Array.mergeSort_perm` gives the same members (`Array.Perm`
     to `List.Perm`, `List.Perm.mem_iff`), and `Array.pairwise_mergeSort` (with `le` transitive and total on the `(lo, hi)`
     pairs: prove both for the two range types, by `UInt8.le_iff_toNat_le` or `char_le_iff` and `omega`) gives
     `List.Pairwise (fun a b => le a b = true) sorted.toList`, i.e. starts are non-decreasing.
  3. The `foldl`. `Array.foldl` over `sorted` is `List.foldl` over `sorted.toList` (`Array.foldl_toList`), and the body
     is `match out.back? >>= (Interval.union · r) with | some u => out.pop.push u | none => out.push r`. State and
     prove by induction on the list, generalizing `out`, the invariant `Inv out rest`: `CanonB out`; the members of `out`
     are the members of the ranges already folded; and for the last range `l` of `out`, `l.start ≤ r.start` for every `r` in
     `rest` (from the pairwise order and, after a merge, because the union keeps `l.start`). The step: if `union l r = some u`
     (`isContiguous`; `union_B_some`, in P13.16's file) then `u` has `l.start` and the larger end, so `out.pop.push u` is
     canonical because `l` was (the range before `l` ends `+ 1` below `l.start`); if `union l r = none` (`union_B_none`)
     then `l.end + 1 < r.start` and `out.push r` is canonical.
  4. `new` is `{ ranges := canonicalize intervals, folded := intervals.isEmpty }`: `canonB_new` and `memB_new` are the two
     `canonicalize` lemmas under `.ranges`.
  5. Helpers to add first: the scalar-value twins of P13.16's byte lemmas `create_B_of_le` and `union_B_some` (`create_U_of_le`, `union_U_some`: the
     same statements with `ClassUnicodeRange`, `Char` and the `toNat` of the `Char`s, proved as the byte ones are: unfold, `by_cases` on the
     two comparisons turned into `toNat` ones by `char_le_iff`, `omega`; do not use `split_ifs`, `tauto` or `by_contra`, which are Mathlib's:
     `by_cases` and `refine Nat.lt_of_not_le fun h => ?_` are core).
- Done when: the eight theorems are proved as printed, each with its axiom guard
  (`Leangrep.RegexSyntax.Hir.canonB_canonicalize`, and so on); the port change is the one line above; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands), and the user's benchmark gate above holds
  (all cases of `scripts/bench.sh -g -n 5 -t 300`, base and new, every case `ok`, none more than 8% slower on the **mean** of five runs,
  the whole table of means in PROGRESS.md and shown to the user); the suite `syntax-interval` still prints
  the 2,000 and 1,500 runs above.
- Done in session 209 (one session, no split). The eight theorems are at the end of `LeangrepProofs/RegexSyntax/Hir/Interval.lean`, each with a guard `[propext, Classical.choice, Quot.sound]`; the proof is generic over `PushView`
  (`canonicalize_spec`, with `canonStep_spec`, `canonFold_spec`, `canonG_of_isCanonical`, `sle_iff`), so the `create_U_of_le`/`union_U_some` twins of the plan's step 5 were already there (P13.36). The port change is the one line (and a header line).
  Benchmark gate: all 47 cases `ok` in both, geometric mean of mergeSort ÷ qsort 1.000; two cases were over 8% in the first pair (`one_dense` +10.5%, `one_invert` +9.0%) and +0.4% and -3.1% on the three paired batches. The whole table of
  means is in PROGRESS.md (session 209) and the coordinator's report. `syntax-interval` prints the 2,000 and 1,500 runs and `7166 passed, 0 failed, 0 skipped`.

### P13.34 `[x]` `union`: the members are those of the two sets, and the result is canonical
- Depends on: P13.33 (Q-28 was answered yes, A-27, so nothing else waits).
- Written in session 184. `memB_union` and `canonB_union` are P13.16's printed statements; the scalar-value twins have the
  same hypotheses with `U` (`ValidU` for membership, `CanonU` for the shape).
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] memB_union: 18000 runs`, `canonB_union: 4139 runs`,
  `[scalar values] memU_union: 24000 runs`, `canonU_union: 7205 runs`, 0 failures each (the inputs are every pair of a
  valid unsorted set, a canonical one and a sorted-with-adjacent-ranges one; a pair the hypotheses reject is not counted,
  which is why the second and fourth counts are smaller). Nothing to add.
- Statements, exactly (after P13.33's, in the same file):
  ```lean
  theorem memB_union (a b : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hb : ValidB b.ranges) (x : UInt8) :
      MemB (a.union b).ranges x ↔ MemB a.ranges x ∨ MemB b.ranges x := by sorry

  theorem canonB_union (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.union b).ranges := by sorry

  theorem memU_union (a b : IntervalSet ClassUnicodeRange) (ha : ValidU a.ranges) (hb : ValidU b.ranges) (x : Char) :
      MemU (a.union b).ranges x ↔ MemU a.ranges x ∨ MemU b.ranges x := by sorry

  theorem canonU_union (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
      CanonU (a.union b).ranges := by sorry
  ```
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code): `IntervalSet.union self other` is `if other.ranges.isEmpty || self.ranges == other.ranges then self else { ranges :=
  canonicalize (self.ranges ++ other.ranges), folded := .. }`. `unfold IntervalSet.union`, `by_cases` on the `Bool` (`simp
  only [Bool.or_eq_true]`), and:
  1. First branch: `other.ranges.isEmpty = true` means no members (`Array.isEmpty_iff`, `memB_iff`); `self.ranges ==
     other.ranges` is `self.ranges = other.ranges` by `eq_of_beq` (the `LawfulBEq` instances of P13.16, and core's
     for `Array`). The result is `self`: membership is `MemB a x ↔ MemB a x ∨ MemB b x` (the second disjunct implies the
     first), the shape is `ha`.
  2. Second branch: `memB_canonicalize` and `canonB_canonicalize` (P13.33) on `a.ranges ++ b.ranges`, valid because both
     are (`ValidB` of an append: `List.mem_append` on `Array.toList_append`); the members of the append are the disjunction.
     The scalar-value twins are the same proofs with `canonU_canonicalize`, `memU_canonicalize`.
- Done when: the four theorems are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.
- Done in session 210 (one session, no split, no port change). The four theorems are at the end of `LeangrepProofs/RegexSyntax/Hir/Interval.lean`, each with a guard `[propext, Classical.choice, Quot.sound]`.
  Each is `unfold IntervalSet.union; split`: the first branch is `self` (`not_memB_of_isEmpty` for an empty `other`, `eq_of_beq` for equal ones), the second is `memB_canonicalize`/`canonB_canonicalize` on the append
  (helpers `memB_append`, `validB_append`, `not_memB_of_isEmpty` and the `U` twins). `syntax-interval` prints the four run lines above.

### P13.35 `[x]` `canonB_ext`: the canonical form is unique (and its scalar-value twin, which needs `¬ GapPair`)
- Depends on: P13.16 (the definitions, `memB_iff`, `canonB_lt`); independent of P13.33 and P13.34.
- Written in session 184. `canonB_ext` is P13.16's printed statement: two canonical arrays with the same members are the
  same array, which is what turns "same members" into "same array" in later proofs. **The scalar-value twin is false as
  it first reads** (`canonU_ext` without a hypothesis): `[0, D7FF] [E000, 10FFFF]` and `[0, 10FFFF]` are both `CanonU` (not
  adjacent as `u32`s, one range) and hold the same scalar values (suite `syntax-interval`, check `canonU_ext counterexample`:
  both canonical, same members, different arrays, and the first has a `GapPair`). With `¬ GapPair` on both arrays it is
  true on 2,371 of 3,004 pairs of canonical sets with the same members (0 failures), which is the statement below.
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] canonB_ext: 8000 runs, 0 failures` (and `(same
  members)`: 4,432 of them, 0 failures), `[scalar values] canonU_ext_of_no_gapPair (same members): 2371 runs, 0 failures`,
  `canonU_ext without the hypothesis`: 3004 runs, 1 failure (expected), and the four `canonU_ext counterexample` checks. For the
  scalar values the checks decide "same members" at the probes (every bound of the generators and its neighbours up to
  two away, which covers every point where a set's membership can change). Nothing to add.
- Statements, exactly:
  ```lean
  /-- The canonical form is unique: this is what turns "same members" into "same array". -/
  theorem canonB_ext (a b : Array ClassBytesRange) (ha : CanonB a) (hb : CanonB b)
      (h : ∀ x, MemB a x ↔ MemB b x) : a = b := by sorry

  theorem canonU_ext_of_no_gapPair (a b : Array ClassUnicodeRange) (ha : CanonU a) (hb : CanonU b)
      (hga : ¬ GapPair a) (hgb : ¬ GapPair b) (h : ∀ x, MemU a x ↔ MemU b x) : a = b := by sorry
  ```
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code): convert to lists and induct on the length of the first (a helper `canonL_ext`, stated on `List ClassBytesRange` with
  `CanonB` written as the list's own `Pairwise`-like condition, then `a.toList = b.toList` gives `a = b` by `Array.ext'`).
  Both lists empty, or the first empty and the second not: an empty array has no member, a canonical non-empty one has
  its first start (`memB_iff`, `validB_iff`). Both non-empty, heads `⟨s, e⟩` and `⟨s', e'⟩`:
  1. `s = s'`: `s` is a member of `b`, so `s' ≤ s` (every member of `b` is at least `b`'s first start: `canonB_lt`);
     symmetric.
  2. `e = e'`: `e` is a member of both, `e + 1` is a member of neither (the next range of `a` starts above `e + 1`, the
     range itself ends at `e`; for bytes `e = 255` ends the argument), so `e' = e` by the same two inequalities.
  3. The tails are canonical with the same members (a member of the tail is not in the head range: `canonB_lt`), and
     one element shorter: the induction hypothesis.
  For `Char`: the same with the successor of a member `c` taken in `Char`s (`D7FF` has successor `E000`, skipping the
  gap): where step 2 says `e + 1`, use that `E000` is a non-member when `e = D7FF`, which is exactly what `¬ GapPair`
  and `CanonU` give (the next range starts above `D7FF + 1 = D800`, as a `u32`, hence, being a scalar value, at
  `E001` or more once it is not `E000`). Without `¬ GapPair` step 2 fails, and the counterexample above shows it must.
- Done when: `canonB_ext` and `canonU_ext_of_no_gapPair` are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing
  under `Leangrep/` changes.

### P13.36 `[x]` `push`: the members gain the interval, the shape is kept (no port change: the loop reduces)
- Depends on: P13.16 (the `LawfulBEq` instances, `union_B_none`, `union_B_some`, `isContiguous_B`, `create_B`; `push` does not call `canonicalize`).
- Written in session 184. `IntervalSet.push` is a binary search (`findIdx?`), a left merge, and a loop with a `break` that
  absorbs the ranges the new interval touches. `memB_push` is P13.16's printed statement; `canonB_push`, `memU_push`,
  `canonU_push` are new, and run.
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] memB_push: 2842 runs`, `canonB_push: 2842 runs`,
  `[scalar values] memU_push: 3274 runs`, `canonU_push: 3274 runs`, 0 failures each (inputs: canonical, valid `r`).
  Nothing to add.
- Statements, exactly:
  ```lean
  theorem memB_push (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (r : ClassBytesRange) (hr : r.start ≤ r.end)
      (x : UInt8) : MemB (a.push r).ranges x ↔ MemB a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end) := by sorry

  theorem canonB_push (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (r : ClassBytesRange)
      (hr : r.start ≤ r.end) : CanonB (a.push r).ranges := by sorry

  theorem memU_push (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (r : ClassUnicodeRange)
      (hr : r.start ≤ r.end) (x : Char) :
      MemU (a.push r).ranges x ↔ MemU a.ranges x ∨ (r.start ≤ x ∧ x ≤ r.end) := by sorry

  theorem canonU_push (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (r : ClassUnicodeRange)
      (hr : r.start ≤ r.end) : CanonU (a.push r).ranges := by sorry
  ```
- **The loop reduces; no port change.** Checked in session 184 (`Loop.lean` in the evidence directory, which compiles):
  `simp only [IntervalSet.push, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]` then `simp [Id.run]`
  turns the `for j in [i:rs.size]` loop into
  `forIn (List.range' i (rs.size - i)) (interval, i) fun j s => match Interval.union s.fst rs[j]! with | some u => pure
  (ForInStep.yield (u, j + 1)) | none => pure (ForInStep.done (s.fst, s.snd))`, a list loop in `Id` with an explicit
  `done`. Prove a lemma about it by induction on the list, in the manner of `forIn_return_find` (Proof patterns): the
  statement is "for `n` and `j`, the loop over `List.range' j n` from `(iv, j)` returns `(iv', s')` with `j ≤ s' ≤ j + n`;
  every range of `rs` from `j` to `s' - 1` is contiguous with the running interval (so is absorbed); either `s' = j + n`
  or `rs[s']!` is not contiguous with `iv'`; and `iv'` has the members of `iv` and of those ranges, `iv'.start` is the
  least of the starts, `iv'.end` the largest of the ends". Each case of the induction is `List.forIn_cons` (or `simp
  [forIn, List.forIn']` if that is the name here), `cases` on `Interval.union`, and the single-range lemmas
  (`union_B_some`, `union_B_none` of P13.16, and their `U` twins, to add: the same statements with `ClassUnicodeRange`).
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code):
  1. `i` is the least index with `!lt rs[i] interval` (`Array.findIdx?`, `getD`): for `k < i`, `lt rs[k] interval`, so
     `lo rs[k] ≤ lo interval`; for `k ≥ i`, `lo rs[k] ≥ lo interval` (sortedness).
  2. `rs[i]! == interval`: the result is `self`; `eq_of_beq`; the interval is a member range, so `memB_push` holds, and
     the shape is `ha`.
  3. Otherwise `start`: if `i > 0` and `union rs[i-1]! interval = some u`, `start = i - 1` and `interval := u` (its start is
     `rs[i-1]!.start`, which is below `interval.start`); else `start = i`, and the non-contiguity of `rs[i-1]!` and
     `interval` gives `rs[i-1]!.end + 1 < interval.start`.
  4. The result `(rs.extract 0 start).push interval' ++ rs.extract stop size`. Members: `Array.toList_extract` and the loop
     lemma. Shape: the ranges of the prefix are canonical (a prefix of a canonical array: `canonB_lt`), the left join is
     step 3, the right join is the loop lemma's "not contiguous" (`interval'.end + 1 < rs[stop]!.start`, using
     `interval'.start ≤ rs[stop]!.start`), the suffix is canonical.
  5. The `Char` twins: `Interval.union` of two `ClassUnicodeRange`s is on `u32` values and `CanonU` is canonical as
     `u32`s, so the proofs are the same with `char_le_iff`; nothing special happens at U+D7FF/U+E000 here.
- Done when: the four theorems are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.

### P13.37 `[x]` `intersect`: the members are the common ones (sorted inputs), the shape is canonical (canonical inputs)
- Depends on: P13.16 (the single-range lemmas `intersect_B_none` and `intersect_B_some`, `isIntersectionEmpty_B`, `create_B_of_le`, the
  `LawfulBEq` instances); their scalar-value twins (`intersect_U_none`, `intersect_U_some`) this task adds.
- Written in session 184. `IntervalSet.intersect` is a two-pointer merge: a `for _ in [0:xs.size + ys.size]` loop whose
  state is `(out, a, b)`, with `break` when a pointer reaches the end of its array. `memB_intersect` (hypothesis `SortedB`: sorted
  and disjoint, adjacent allowed; the run shows adjacent ranges are fine) and `canonB_intersect` (canonical inputs) are
  P13.16's printed statements; the others are their scalar-value twins (`SortedU`, `CanonU`).
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] memB_intersect: 10792 runs`, `canonB_intersect: 4139 runs`,
  `[scalar values] memU_intersect: 15463 runs`, `canonU_intersect: 7205 runs`, and `memU_intersect, memU_difference (an
  argument is a negation): 6147 runs` (a negation across the gap is sorted and not canonical, and `intersect` is still
  right on it, which is the path of `GrepRegex.stripFromMatchAscii`), 0 failures each. Nothing to add.
- Statements, exactly:
  ```lean
  theorem memB_intersect (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
      MemB (a.intersect b).ranges x ↔ MemB a.ranges x ∧ MemB b.ranges x := by sorry

  theorem canonB_intersect (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.intersect b).ranges := by sorry

  theorem memU_intersect (a b : IntervalSet ClassUnicodeRange) (ha : SortedU a.ranges) (hb : SortedU b.ranges) (x : Char) :
      MemU (a.intersect b).ranges x ↔ MemU a.ranges x ∧ MemU b.ranges x := by sorry

  theorem canonU_intersect (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
      CanonU (a.intersect b).ranges := by sorry
  ```
- **The loop reduces; no port change.** Checked in session 184 (`Loop2.lean`, compiles): after `simp only [IntervalSet.intersect,
  Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]; simp [Id.run]` the loop is `forIn (List.range' 0
  (xs.size + ys.size)) (#[], 0, 0) fun _ s => match Interval.intersect xs[s.2.1]! ys[s.2.2]! with | some ab => if hi ..
  < hi .. then (if s.2.1 + 1 = xs.size then done else yield) .. | none => ..`: a list loop in `Id` with explicit
  `done`/`yield`, no stuck `forIn`.
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code):
  1. Prove a loop lemma by induction on the list (`List.forIn_cons`), generalizing the state `(out, a, b)` and the fuel
     `n` (the list is `List.range' s n`): if `a < xs.size`, `b < ys.size` and `(xs.size - a) + (ys.size - b) ≤ n + 1` then
     the loop returns `(out', a', b')` with `a' = xs.size ∨ b' = ys.size` (the `break`) and `out'` described by the
     invariant. The fuel suffices because each round raises `a + b` by one and breaks when a pointer reaches its end:
     the loop needs at most `xs.size + ys.size - 1` rounds.
  2. The invariant (two pointers, the usual one): the members of `out` are exactly the common points `x < T` where `T =
     max xs[a].start ys[b].start` (and every common point at or above `T` is in `xs[a:] ∩ ys[b:]`); the side conditions
     the step needs: every range before `a` ends below `ys[b].end` and every range before `b` ends below `xs[a].end`
     (the discarded range is the one that ends first), `out`'s last range ends before `T`. The step: the pair's
     intersection (`intersect_B_some`/`intersect_B_none`: `⟨max starts, min ends⟩` or nothing) is pushed, the range that
     ends first is advanced past; the points it shared with later ranges of the other array: none, by sortedness
     (`ha`, `hb`: `rs[k].end < rs[k+1].start`).
  3. `memB_intersect`: the loop ends with `a = xs.size ∨ b = ys.size`; then no common point is left (at or above `T` the
     common points are in the exhausted array's remainder, empty); the early returns (`self.ranges.isEmpty`; `other` empty
     gives `#[]`) are the empty-set cases (`memB_iff`).
  4. `canonB_intersect`: consecutive outputs come from pairs `(i, j)` then `(i', j')` with `i < i'` or `j < j'`; the
     first ends at most at `xs[i].end` and `ys[j].end`, the second starts at least at `xs[i'].start` and `ys[j'].start`; if
     `i < i'` then `xs[i].end + 1 < xs[i'].start` (canonical), else `ys[j].end + 1 < ys[j'].start`; each output is a valid
     range (`intersect_B_some`).
  5. Scalar values: same, `canonU_intersect` with `u32` adjacency; `memU_intersect` needs only sortedness (so it holds for
     negations that crossed the gap).
- Done when: the four theorems are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.

### P13.38 `[x]` `difference`: the members are `a` without `b` (sorted inputs), the shape is canonical (canonical inputs)
- Depends on: P13.37 (its loop lemma and style); P13.16's `difference_B_*` single-range lemmas.
- Written in session 184. The hardest of the set operations: `IntervalSet.difference` is a loop in a loop, with state
  `(out, a, b)` outside and `(out, b, range, lost)` inside, three `break`s and a `continue`. `memB_difference`,
  `canonB_difference` and `memU_difference` are P13.16's printed statements (the third is printed there, with `SortedU`);
  `canonU_difference` is the twin of the second.
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] memB_difference: 10792 runs`, `canonB_difference: 4139
  runs`, `[scalar values] memU_difference: 15463 runs`, `canonU_difference: 7205 runs`, and `memU_intersect, memU_difference
  (an argument is a negation): 6147 runs`, 0 failures each. Nothing to add.
- Statements, exactly:
  ```lean
  theorem memB_difference (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
      MemB (a.difference b).ranges x ↔ MemB a.ranges x ∧ ¬ MemB b.ranges x := by sorry

  theorem canonB_difference (a b : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (hb : CanonB b.ranges) :
      CanonB (a.difference b).ranges := by sorry

  theorem memU_difference (a b : IntervalSet ClassUnicodeRange) (ha : SortedU a.ranges) (hb : SortedU b.ranges) (x : Char) :
      MemU (a.difference b).ranges x ↔ MemU a.ranges x ∧ ¬ MemU b.ranges x := by sorry

  theorem canonU_difference (a b : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hb : CanonU b.ranges) :
      CanonU (a.difference b).ranges := by sorry
  ```
- **The loops reduce; no port change.** Checked in session 184 (`Loop2.lean`): after `simp only [IntervalSet.difference,
  Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]; simp [Id.run]` the outer loop is `forIn (List.range' 0
  (xs.size + ys.size)) (#[], 0, 0) fun _ s => if xs.size ≤ s.2.1 ∨ ys.size ≤ s.2.2 then done .. else if hi ys[b]! < lo
  xs[a]! then yield (.., b + 1) else if hi xs[a]! < lo ys[b]! then yield (out.push xs[a]!, a + 1, b) else do let s' ← forIn
  (List.range' b (ys.size - b)) (out, b, xs[a]!, false) (fun _ t => ..); if s'.lost = false then yield .. else yield ..`,
  with the inner loop an ordinary list loop whose body has the three `done`s and the `yield` as `ForInStep`s.
  `Interval.difference` appears as a `match` on its pair.
- How, in steps (a plan, not a tried proof; each step a lemma; the single-range cases are `difference_B_subset`, `difference_B_disjoint`,
  `difference_B_lower`, `difference_B_upper`, `difference_B_both` of P13.16: the `(none, none)`, `(some a, none)`,
  `(some ⟨a.start, b.start - 1⟩, none)`, `(some ⟨b.end + 1, a.end⟩, none)` and two-part results):
  1. The inner loop, by induction on its list. Statement: from `(out, b, range, lost = false)` with `range` valid and
     intersecting `ys[b]`, the loop absorbs every `ys[k]` that intersects `range`: it returns `(out', b', range', lost')`
     where the members of `out' ++ [range' unless lost']` are those of `out ++ [range]` minus the members of the `ys[b..b')`
     it touched, `b'` is the first `b` not yet past `range`'s end (the `break` on `hi ys[b] > hi old`, which keeps `b`
     on a range that reaches past `a`'s: it may touch the next `a`), `lost' = true` when everything was removed.
     The pieces pushed into `out` are below the surviving `range'` (the `(some r1, some r2)` case pushes the lower part).
  2. The outer loop, by induction on its list with the fuel argument of P13.37 step 1 (each round moves `a` or `b`; the
     inner loop does not change `a`). The invariant: the members of `out ++ xs.extract a` minus `ys` are the members
     of `xs` minus `ys`; every range of `ys` before `b` ends below `xs[a].start`; `out` is sorted and ends before `xs[a].start`.
  3. The final result `{ ranges := out ++ xs.extract a xs.size .. }`: `memB_difference` from the invariant at loop exit
     (`a = xs.size ∨ b = ys.size`: in the second case the rest of `xs` is untouched by `ys`).
  4. `canonB_difference`: `out` is a list of ranges obtained by cutting canonical `xs` ranges at `ys` ranges: two pieces of
     one `xs` range are separated by a whole `ys` range (so by at least one value, hence `+ 1 <`; here `canonical` for `ys`
     is not even needed, `SortedB` is enough), pieces of different `xs` ranges inherit `xs`' separation.
  5. Scalar values: `memU_difference` needs `SortedU` only, so it holds for the negation across the gap; `canonU_difference`
     is the twin of step 4 on `u32` adjacency. `Bound.decrement`/`Bound.increment` for `Char` skip the gap, so the single-range
     `Char` lemmas (`difference_U_*`, to add, the twins of `difference_B_*`) have the extra case where `b.start` is `E000`
     (`decrement` is `D7FF`) or `b.end` is `D7FF` (`increment` is `E000`): the piece is then a range of scalar values,
     and `char_toNat_ofNat`, `incU_toNat`, `decU_toNat` (P13.16) give its bounds.
  A first session may finish step 1 and 2 only: split the task (rule 7, P13.38a/b), each with its own "done when".
- Done when: the four theorems are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.

### P13.39 `[x]` `negate`: the shape of the result (`canonB_negate`, `sortedU_negate`, and the canonical twin without a gap pair)
- Depends on: P13.16 (`memB_negate`, `memU_negate`, `negate_ranges_toList`, `midU_mem`, `headU_mem`, `tailU_mem`, `gaps_iff`).
- Written in session 184. P13.16 proved what `negate` contains; this task proves what its output looks like.
  `canonB_negate` and `sortedU_negate` are P13.16's printed statements (the second says: with the pair the result is
  sorted and disjoint, but not always canonical, 31 of 20,000 runs), `canonU_negate_of_no_gapPair` is new.
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] canonB_negate: 2842 runs`, `[scalar values]
  sortedU_negate: 3274 runs`, `canonU_negate_of_no_gapPair: 2864 runs`, 0 failures each. Nothing to add.
- Statements, exactly:
  ```lean
  theorem canonB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) : CanonB a.negate.ranges := by sorry

  /-- With the pair, the result is sorted and disjoint but not always canonical (run: 31 of 20,000). -/
  theorem sortedU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) : SortedU a.negate.ranges := by sorry

  theorem canonU_negate_of_no_gapPair (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (hg : ¬ GapPair a.ranges) :
      CanonU a.negate.ranges := by sorry
  ```
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code): `negate_ranges_toList` (P13.16) gives the output as `head ++ mids ++ tail`, with `head = [create min (s0 - 1)]` when
  `s0 > 0`, `mid i = create (e_{i-1} + 1) (s_i - 1)` for `1 ≤ i < n` and `tail = [create (e_{n-1} + 1) max]` when `e_{n-1} < max`.
  For bytes, canonical input makes every `create` unswapped (`e_{i-1} + 1 < s_i`), and consecutive outputs are separated by
  the input range between them: `mid_i.end + 1 = s_i < e_i + 1 ≤ mid_{i+1}.start` (as naturals). The two edges (`head`,
  `tail`) are the same with `0` and `max`. State it as: element `k` of the output list is a valid range and its end plus 2
  is at most the next one's start; turn that into `CanonB` by `Array` indexing (`Array.getElem_toList`, `getB`).
  For scalar values: with no `GapPair` every `mid` is unswapped, and `decU_toNat`/`incU_toNat` give the same arithmetic as
  bytes except at D7FF/E000, where the skipped gap makes the neighbour's bound jump (`midU_mem`'s proof has the cases); with a
  `GapPair` the one swapped `mid` is `[D7FF, E000]`, whose neighbours are still strictly apart, so the result is sorted
  (`rs[k].end < rs[k+1].start`) but may have two adjacent ranges (the 31 of 20,000), which is why `sortedU_negate` does not say
  `CanonU`. `canonU_negate_of_no_gapPair`: the same, with the arithmetic of `u32` adjacency.
- Done when: the three theorems are proved as printed, each with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.

### P13.40 `[x]` `caseFoldSimple` (bytes): the members gain the other ASCII case
- Depends on: P13.33 (`memB_canonicalize`; Q-28 was answered yes, A-27) and P13.16 (the definitions).
- Written in session 184. `IntervalSet.caseFoldSimple` takes the per-range folding function as an argument (the Unicode
  one needs the case-folding table); the statement is for bytes, with `ClassBytesRange.caseFoldSimple` and ASCII case
  (`swapCase`). **There is no `Char` twin in this phase**: it would need a specification of `ClassUnicodeRange`'s
  folding against the Unicode table, a theorem about data (the generated tables, `UnicodeTables`), which this phase does
  not plan. The statement depends on the flag: `a.folded = true` is a promise (`FoldedOk`: the set is closed under ASCII
  case), and the theorem is for sets that keep it (a set whose flag lies is not covered: the run built 1,960 of them
  and refused them by the hypothesis).
- Run first (rule 3): suite `syntax-interval`, session 184: `[bytes] memB_caseFoldSimple: 10040 runs, 0 failures` (inputs:
  valid unsorted, canonical, sorted-adjacent, the folded result of a canonical set, and sets whose flag was forced to
  `true`, the last kind only where `FoldedOk` holds), and `(sets whose flag lies, which FoldedOk refuses): 1960 runs`.
  Nothing to add.
- Statements, exactly (`swapCase` and `FoldedOk` are definitions, pasted as printed in P13.16):
  ```lean
  /-- The other ASCII case of a letter. -/
  def swapCase (x : UInt8) : Option UInt8 :=
    if 65 ≤ x ∧ x ≤ 90 then some (x + 32) else if 97 ≤ x ∧ x ≤ 122 then some (x - 32) else none

  /-- What `folded = true` promises: the set is closed under ASCII case. -/
  def FoldedOk (s : IntervalSet ClassBytesRange) : Prop :=
    s.folded = true → ∀ x y, MemB s.ranges x → swapCase x = some y → MemB s.ranges y

  theorem memB_caseFoldSimple (a : IntervalSet ClassBytesRange) (ha : ValidB a.ranges) (hf : FoldedOk a) (x : UInt8) :
      MemB (a.caseFoldSimple ClassBytesRange.caseFoldSimple).ranges x ↔
        MemB a.ranges x ∨ ∃ y, swapCase x = some y ∧ MemB a.ranges y := by sorry
  ```
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code): `IntervalSet.caseFoldSimple self f` is `if self.folded then self else { ranges := canonicalize (self.ranges.foldl
  (init := self.ranges) fun acc r => f r acc), folded := true }`. First branch: `hf` gives `MemB a x ∧ swapCase x = some y →
  MemB a y`, so the right side `MemB a x ∨ ∃ y, swapCase x = some y ∧ MemB a y` is `MemB a x`. Second branch:
  1. `ClassBytesRange.caseFoldSimple r acc` appends at most two ranges to `acc` (`Array.push` twice, each guarded by
     `!isIntersectionEmpty (new 'a' 'z') r` resp. `(new 'A' 'Z') r`): prove, from `isIntersectionEmpty_B` and `omega` on
     `max`/`min`, that the appended ranges are valid and that `x` is in them exactly when `x` is an upper (lower) case
     letter whose lower (upper) case twin `y` (`x ± 32`) is in `r`.
  2. The `foldl` over `a.ranges` with `init := a.ranges`: induction on the list (`Array.foldl_toList`, the pattern of
     `new_eq` in P13.3): the members of the accumulator are the members of `a` or of an `r` mapped by `swapCase`.
  3. `memB_canonicalize` (P13.33, so `ValidB` of the accumulator: from `ha` and step 1) finishes.
- Done when: `memB_caseFoldSimple` is proved as printed, with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under
  `Leangrep/` changes.
- Done in session 211 (one session, no split, no port change). `memB_caseFoldSimple` is at the end of `LeangrepProofs/RegexSyntax/Hir/Interval.lean`, with `swapCase` and `FoldedOk` pasted as printed and the guard
  `[propext, Classical.choice, Quot.sound]`. The folded branch returns `a` (`swapCase_inv`: `swapCase` is an involution, so `hf` gives the second disjunct back); the other is `memB_canonicalize` of the fold. The fold is `cfFold` (induction on
  the list after `Array.foldl_toList`), one round is `cfr_spec`, from `lowStep` and `upStep` (the two guarded pushes, each by `cfr_low`/`cfr_up`: the pushed range is valid, by `isIntersectionEmpty_B`, `toNat_maxB`/`toNat_minB` and
  `omega`, and its members are the twins) and `swap_iff` (`swapCase` in natural numbers). `syntax-interval` prints the two run lines above.

### P13.41 `[x]` `Utf8Sequences.next` and `toArray` total (the port change: a weight on the range stack)
- Depends on: P13.16 (the suite `syntax-utf8` checks of session 184). Independent of P13.33 to P13.40.
- Written in session 184. `Utf8Sequences.next` and `toArray.go` are `partial def`s: Lean gives no equation for them, so
  nothing can be proved about the sequences until they are total. **The measure of P13.16's first text was wrong** (`4 *
  size - 1` for a range with `start ≤ end`, 1 for one without): for an empty range that `ScalarRange.split` still splits
  (`⟨DA00, D800⟩`: `start < E000`, `end > D7FF`) both parts are empty too, weight `1 + 1 > 1`. The run found it (suite
  `syntax-utf8`: the first text's weight fails 16 of 3,306 splits, the one below 0). The weight is `4 * size - 1` for a
  range with `start ≤ end` (`size` in `u32` values), 3 for an empty range that `split` splits, 1 for any other empty range.
  Each of the four recursive calls of `next` (the surrogate split, the length split and the continuation split, which are Rust's `continue 'INNER`s, and the skip of an empty range) is on a stack that weighs less.
- Run first (rule 3): suite `syntax-utf8` (`Tests/SyntaxUtf8.lean`, session 184, section "Run first for the tasks that
  follow P13.16") already runs the four facts the termination proof needs, on the definitions printed below (the suite has its
  own copy, `rangeWeight`, `stackWeight`, and `splitContinuationCopy`, a copy of the `private` function; this task removes the
  `private` and may delete the copy): `weight: split children weigh less than r: 3306 runs, 0 failures`, `length-split
  children ...: 1562 runs, 0 failures`, `continuation-split children ...: 882 runs, 0 failures`, `next yields a stack that
  weighs less: 2928 runs, 0 failures`, and, for the first text, `weight of the first text ...: 3306 runs, 16 failures`
  (expected). Nothing to add.
- The port change (rule 7), printed because it compiled (`Utf8T.lean` in the evidence directory: the port file with exactly
  this text, `lake env lean` accepts it; the only `sorry`s are the four `decreasing_by` goals and `next_weight_lt`, which are the
  task). It equals the `partial` version: the iterator on 20,000 random stacks of one to four ranges (bounds from a list of
  encoding borders, the gap and the surrogates; empty ranges included), `toArray` of the `partial` and of this text:
  0 differences (`EqCheck.lean`). In `Leangrep/RegexSyntax/Utf8.lean`: remove `private` from `splitContinuation`; add the
  two definitions before `structure Utf8Sequences`; replace `partial def next` and `partial def toArray` by:

  ```lean
  /-- The weight of one range of the stack, which `Utf8Sequences.next` makes smaller at every step:
  `4 * size - 1` for a range with `start ≤ end` (`size` counted in `u32` values), 3 for an empty range
  that `ScalarRange.split` still splits, 1 for any other empty range. -/
  def ScalarRange.weight (r : ScalarRange) : Nat :=
    if r.start ≤ r.end then 4 * (r.end.toNat - r.start.toNat + 1) - 1
    else if r.split.isSome then 3 else 1

  /-- The weight of a stack of ranges: the sum of the weights of its ranges. -/
  def stackWeight (st : Array ScalarRange) : Nat := (st.toList.map ScalarRange.weight).sum
  ```
  and

  ```lean
  /-- `Iterator::next`: the next sequence and the iterator after it, or `none` at the end. The
  recursion of Rust's labelled loops, written out: every recursive call is on a stack that weighs less
  (`stackWeight`). -/
  def next (self : Utf8Sequences) : Option (Utf8Sequence × Utf8Sequences) :=
    match hb : self.rangeStack.back? with
    | none => none
    | some r =>
      let rest : Utf8Sequences := { rangeStack := self.rangeStack.pop }
      match hs : r.split with
      | some (r1, r2) =>
        -- `continue 'INNER` with a narrowed `r`: push both parts, the narrowed one last.
        next ((rest.push r2.start r2.end).push r1.start r1.end)
      | none =>
        if hv : r.isValid = false then next rest
        else
          match hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
              let max := maxScalarValue i
              r.start ≤ max && max < r.end) with
          | some i =>
            let max := maxScalarValue i
            next ((rest.push (max + 1) r.end).push r.start max)
          | none =>
            match r.asAscii with
            | some asciiRange => some (.one asciiRange, rest)
            | none =>
              match hc : splitContinuation r with
              | some (pushed, narrowed) =>
                next ((rest.push pushed.start pushed.end).push narrowed.start narrowed.end)
              | none =>
                let (start, «end») := r.encode
                some (Utf8Sequence.fromEncodedRange start «end», rest)
  termination_by stackWeight self.rangeStack
  decreasing_by all_goals sorry

  private theorem next_weight_lt (it : Utf8Sequences) (s : Utf8Sequence) (it' : Utf8Sequences)
      (h : it.next = some (s, it')) : stackWeight it'.rangeStack < stackWeight it.rangeStack := by sorry

  /-- Every remaining sequence, in order (`collect::<Vec<_>>()`). -/
  def toArray (self : Utf8Sequences) : Array Utf8Sequence :=
    go self #[]
  where
    go (it : Utf8Sequences) (acc : Array Utf8Sequence) : Array Utf8Sequence :=
      match _h : it.next with
      | some (s, it') => go it' (acc.push s)
      | none => acc
    termination_by stackWeight it.rangeStack
    decreasing_by exact next_weight_lt it s it' _h
  ```
  (`next_weight_lt` stands between `next` and `toArray`, where the file's order wants it. The proof of `toArray`'s `decreasing_by`
  is one `exact`; `_h` is named with an underscore because `h` used only in `decreasing_by` makes the unused-variable linter
  warn, and the build must stay at its one known warning. If `hb`, `hs`, `hv`, `hl` or `hc` warn in `next` once the goals are
  proved, rename them `_hb`, and so on, and use them under the new names.) Update the module header's sentence about
  "one recursive function" to say what `next` does now.
- Split, if the session ends before the whole task is done (rule 7), into two tasks with these "done when" lines. **P13.41a**: the twelve mask facts
  below, proved by hand (no `bv_decide`; recipe in P13.21's "Do") in `LeangrepProofs/BitMask.lean`, each with an axiom guard that lists only
  `propext`, `Classical.choice`, `Quot.sound`; nothing under `Leangrep/` changes; the four commands pass. **P13.41b**: everything else of this
  task, copying P13.41a's proofs as `private` lemmas of `Utf8.lean` (the port cannot import the proof library), with this task's "done when".
  The twelve, which elaborate with `sorry` (`or_mask_lt_6` is `or_mask_lt` of P13.16, proved there by `bv_decide`; P13.21 replaces it):
  ```lean
  theorem le_or_mask_6 (x : UInt32) : x ≤ (x ||| 0x3F) := by sorry

  theorem or_mask_lt_6 (x y : UInt32) (h : (x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F)) (hxy : x ≤ y) :
      (x ||| 0x3F) < y := by sorry

  theorem and_mask_le_6 (y : UInt32) : (y &&& ~~~0x3F) ≤ y := by sorry

  theorem lt_and_mask_6 (x y : UInt32) (h : (x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F)) (hxy : x ≤ y) :
      x < (y &&& ~~~0x3F) := by sorry

  theorem le_or_mask_12 (x : UInt32) : x ≤ (x ||| 0xFFF) := by sorry

  theorem or_mask_lt_12 (x y : UInt32) (h : (x &&& ~~~0xFFF) ≠ (y &&& ~~~0xFFF)) (hxy : x ≤ y) :
      (x ||| 0xFFF) < y := by sorry

  theorem and_mask_le_12 (y : UInt32) : (y &&& ~~~0xFFF) ≤ y := by sorry

  theorem lt_and_mask_12 (x y : UInt32) (h : (x &&& ~~~0xFFF) ≠ (y &&& ~~~0xFFF)) (hxy : x ≤ y) :
      x < (y &&& ~~~0xFFF) := by sorry

  theorem le_or_mask_18 (x : UInt32) : x ≤ (x ||| 0x3FFFF) := by sorry

  theorem or_mask_lt_18 (x y : UInt32) (h : (x &&& ~~~0x3FFFF) ≠ (y &&& ~~~0x3FFFF)) (hxy : x ≤ y) :
      (x ||| 0x3FFFF) < y := by sorry

  theorem and_mask_le_18 (y : UInt32) : (y &&& ~~~0x3FFFF) ≤ y := by sorry

  theorem lt_and_mask_18 (x y : UInt32) (h : (x &&& ~~~0x3FFFF) ≠ (y &&& ~~~0x3FFFF)) (hxy : x ≤ y) :
      x < (y &&& ~~~0x3FFFF) := by sorry
  ```
- How (a plan, not a tried proof; the statements are run and compile, the steps are the author's reading of the code):
  1. The four goals of `next`'s `decreasing_by` (`trace_state` in `all_goals` shows them; each is a `stackWeight` of the pushed
     stack against `stackWeight self.rangeStack`). Prove one lemma about `stackWeight` first: for `self.rangeStack.back? = some r`,
     `stackWeight self.rangeStack = stackWeight self.rangeStack.pop + r.weight`, and `stackWeight (st.push a).. = stackWeight st +
     a.weight` (`Array.toList_push`, `List.sum_append`; `Array.toList_pop` is `toList` of `pop` as `dropLast`, `Array.back?_eq_getElem?` turns
     `back?` into an index; the stack is non-empty here, so `toList = dropLast ++ [r]`, `List.dropLast_concat_getLast`). Then each goal is: `r.split = some (r1, r2)`: `r1.weight + r2.weight < r.weight`; an empty
     `r` is skipped: `0 < r.weight` (weight is at least 1); the length split: the two parts' weights sum below `r`'s; the
     continuation split: the same. The three weight facts below are the ones the suite runs, as statements (`next_weight_lt`, the fourth, is printed above):

  ```lean
  private theorem weight_split (r r1 r2 : ScalarRange) (h : r.split = some (r1, r2)) :
      r1.weight + r2.weight < r.weight := by sorry

  private theorem weight_lengthSplit (r : ScalarRange) (i : Nat) (hv : r.isValid = true) (hs : r.split = none)
      (h : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = some i) :
      (⟨maxScalarValue i + 1, r.end⟩ : ScalarRange).weight + (⟨r.start, maxScalarValue i⟩ : ScalarRange).weight <
        r.weight := by sorry

  private theorem weight_continuation (r p n : ScalarRange) (hv : r.isValid = true) (hs : r.split = none)
      (hl : (List.range' 1 (MAX_UTF8_BYTES - 1)).find? (fun i =>
        let max := maxScalarValue i
        r.start ≤ max && max < r.end) = none)
      (h : Utf8Sequences.splitContinuation r = some (p, n)) : p.weight + n.weight < r.weight := by sorry
  ```
     (The three are `private` lemmas of the port module, placed before `next` (`weight_continuation` after `splitContinuation`); `decreasing_by` needs them
     there: a port module holds only the termination proofs of its own definitions and a `private` lemma they need.)
  2. `weight_split`: `split` gives `⟨start, D7FF⟩` and `⟨E000, end⟩`; unfold `weight`, `UInt32.le_iff_toNat_le`, `omega`; the case of
     an empty `r` that is splittable has weight 3 and two empty children of weight 1 each, and a valid `r` gives
     children of weights `4 (D7FF - start + 1) - 1` (or 1) and `4 (end - E000 + 1) - 1` (or 1) against `4 (end - start + 1) - 1`.
  3. `weight_lengthSplit`: `find?` returned `some i` with `i ∈ [1, 3]` (`List.find?_some`, `List.mem_range'_1`) and
     `r.start ≤ max_i < r.end`; `maxScalarValue i` is a literal for `i = 1`, `2`, `3` (get `i = 1 ∨ i = 2 ∨ i = 3` from `List.mem_range'_1` and `omega`, then `rcases` and `simp [maxScalarValue]`; `interval_cases` is Mathlib's); the two parts have sizes
     `max - start + 1` and `end - max` that sum to `r`'s: `omega`.
  4. `weight_continuation`: **this is where the masks come in.** `splitContinuation r = some (p, n)` unfolds (`List.findSome?_eq_some_iff`)
     to an `i ∈ [1, 3]` with `m = 2^(6 i) - 1` and one of two cases: `s &&& m ≠ 0`, `p = ⟨(s ||| m) + 1, e⟩`, `n = ⟨s, s ||| m⟩`; or
     `e &&& m ≠ m`, `p = ⟨e &&& ~~~m, e⟩`, `n = ⟨s, (e &&& ~~~m) - 1⟩`. The weights sum below `r`'s once `s ≤ s ||| m`,
     `(s ||| m) < e` (high parts differ and `s ≤ e`), `s < e &&& ~~~m` and `e &&& ~~~m ≤ e` are known, all for `m` in `0x3F`, `0xFFF`, `0x3FFFF`.
     The port cannot use `bv_decide` (the proof library's one place, PLAN.md rule 5, is `LeangrepProofs/BitMask.lean`); prove them
     here by hand as `private` lemmas about `UInt32`, by the recipe of P13.21 ("Do": `x &&& m = x % 2^k`, `x ||| m = x - x % 2^k + (2^k - 1)`,
     `Nat.and_two_pow_sub_one_eq_mod`, `UInt32.toNat_and`, `UInt32.toNat_or`, `UInt32.toNat_not`, then `omega`). That recipe was not
     tried in session 184; the statements it must prove are printed in the next bullet, and they are true (`Masks.lean` in the evidence
     directory proves each by `bv_decide`).
  5. `next_weight_lt`: by strong induction on `stackWeight it.rangeStack` (as `findByteFrom_spec` inducts on its measure), `rw [next]`
     (not `unfold`: Proof patterns), `split` on each `match`/`if`; each recursive call is the induction hypothesis (the result of
     the recursive `next` is the result of this one) with the weight lemma, and each of the two `some (.., rest)` returns is
     `stackWeight rest.rangeStack < stackWeight self.rangeStack` since `rest` is the pop of a range of weight at least 1.
- Done in session 190 (one session, no split; PROGRESS.md has the numbers). The printed text went in as printed, with these differences: `hs` and `hl`
  of `weight_lengthSplit` and `weight_continuation` that the proofs do not use are `_hs`, `_hl` (the build must stay at one warning), and `next`'s
  `hb`, `hs`, `hv`, `hc` are `_hb`, `_hs`, `_hv`, `_hc`. The twelve mask facts are not twelve lemmas of the port: they are four `private` lemmas generic in the
  mask (`le_or_mask`, `or_mask_lt`, `and_mask_le`, `lt_and_mask`, each taking `m`, `k` and `m.toNat = 2 ^ k - 1`) over three `Nat` lemmas (`and_notMask`, `or_mask`,
  `testBit_notMask`, by `Nat.testBit` extensionality; `Nat.and_two_pow_sub_one_eq_mod` alone does not give `x &&& ~~~m`) and one arithmetic lemma (`arith`), used at
  `k = 6 * i` for `i` in 1, 2, 3. They are proved by hand with the three standard axioms only; `LeangrepProofs/BitMask.lean` is unchanged (P13.21 still replaces
  `or_mask_lt` there, and can copy these). Helper lemmas besides the printed ones: `stackWeight_push`, `stackWeight_pop`, `stackWeight_lt_pop`, `stackWeight_lt_two`,
  `ScalarRange.one_le_weight`, `weight_of_le`, `maxScalarValue_le`, `toNat_add_one`, `toNat_sub_one`. `decreasing_by` is four bullets, each `stackWeight_lt_two` or
  `stackWeight_lt_pop` with a weight fact; `next_weight_lt` is `Nat.strongRecOn` on the weight, `rw [next] at h`, `split at h`, `refine Nat.lt_trans (ih ..)`.
- Benchmark gate (rule 7): `start_unicode start_unicode_casei start_literal tree_unicode_word tree_unicode_greek one_unicode_boundary` (the cases that build Unicode
  classes); base binary: copy `.lake/build/bin/leangrep` before editing. The base case is not measured in session 184: the code printed above was
  compiled, not benchmarked.
- Done when: `next` and `toArray` are total as printed (no `partial`, no `sorry`); `next_weight_lt` and the four weight facts are proved (as
  `private` lemmas in `Utf8.lean`); `Tests/SyntaxUtf8.lean` has no copy of `splitContinuation` and its weight checks use the port's
  definitions, and `lake test -- syntax-utf8` prints the counts above; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); every benchmark case `ok`, none more than
  8% slower than the base.

### P13.42 `[x]` What `next` yields: the shape of a sequence, the first and last sequence of a range, and `toArray_ordered`
- Depends on: P13.41.
- Written in session 184. The forward NFA compiler (`Utf8Compiler.add`) needs the sequences of a range in an order where each one
  differs from the previous at its first non-shared position and is strictly greater there; Rust asserts it, the port dropped
  the assert, and `addSuffix` would read `ranges[0]!` of an empty slice if it failed. `toArray_ordered` is that assert as a theorem
  (P13.16's printed statement). Three statements prepare it, each run: `Shape` (every yielded sequence is single bytes, then one
  range, then `[80-BF]`s: `E0 [A0-BF] [80-BF]`, `E1-EC [80-BF] [80-BF]`, `ED [80-9F] [80-BF]`, `F0 [90-BF] [80-BF] [80-BF]`), and
  that the first and last sequence of `new lo hi` accept `enc lo` and `enc hi`.
- Run first (rule 3): suite `syntax-utf8`, session 184: `toArray_ordered: 2718 runs, 0 failures`; `shape of every yielded sequence: 5776
  runs, 0 failures`; `first and last sequence of a range accept enc lo and enc hi: 630 runs, 0 failures`. Nothing to add. (`toArray_ordered`'s
  run is on every pair of encoding borders and 1,500 random pairs, hypotheses none: `lo > hi` gives no sequence.)
- Statements, exactly (`namespace Leangrep.RegexSyntax.Utf8`, `open Leangrep.RegexSyntax.Hir`, in `LeangrepProofs/RegexSyntax/Utf8.lean`,
  new; `enc`, `Accepts`, `Step`, `Ordered` are the definitions printed in P13.16; they elaborate with `sorry`, `Stmts2.lean`):
  ```lean
  /-- The UTF-8 encoding of a scalar value. -/
  def enc (c : Char) : ByteArray := ⟨(String.utf8EncodeChar c).toArray⟩

  /-- The sequence accepts exactly these bytes (`Utf8Sequence.matches` alone tests a prefix). -/
  def Accepts (s : Utf8Sequence) (b : ByteArray) : Prop := s.len = b.size ∧ s.matches b = true

  /-- What `Utf8Compiler.add` needs of `t` added after `p`: they share `k` equal leading ranges, `k`
  is inside both, and `t`'s range at `k` lies wholly after `p`'s. Rust asserts `k < t.len`; the port
  dropped the assert and reads `ranges[0]!` of an empty slice when it fails. -/
  def Step (p t : Utf8Sequence) : Prop :=
    ∃ k, k < p.len ∧ k < t.len ∧ (∀ j, j < k → p.asSlice[j]! = t.asSlice[j]!) ∧
      p.asSlice[k]!.end < t.asSlice[k]!.start

  def Ordered (ss : Array Utf8Sequence) : Prop := ∀ i, i + 1 < ss.size → Step ss[i]! ss[i + 1]!

  /-- The shape of what `next` yields. -/
  def Shape (s : Utf8Sequence) : Prop :=
    ∃ k, k < s.len ∧ (∀ j, j < k → s.asSlice[j]!.start = s.asSlice[j]!.end) ∧
      (∀ j, k < j → j < s.len → s.asSlice[j]!.start = 0x80 ∧ s.asSlice[j]!.end = 0xBF) ∧
      s.asSlice[k]!.start ≤ s.asSlice[k]!.end

  theorem toArray_shape (lo hi : Char) : ∀ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList → Shape s := by sorry

  theorem toArray_first (lo hi : Char) (h : lo ≤ hi) :
      ∃ s, (Utf8Sequences.new lo hi).toArray[0]? = some s ∧ Accepts s (enc lo) := by sorry

  theorem toArray_last (lo hi : Char) (h : lo ≤ hi) :
      ∃ s, (Utf8Sequences.new lo hi).toArray.back? = some s ∧ Accepts s (enc hi) := by sorry

  theorem toArray_ordered (lo hi : Char) : Ordered (Utf8Sequences.new lo hi).toArray := by sorry
  ```
- How (a plan, not a tried proof: the run says the statements are true, and the leaf structure below is what the run's
  shape check found):
  1. The stack. For `new lo hi` the stack is `[⟨lo, hi⟩]`. Invariant of every stack `next` sees: from top to bottom the
     ranges are disjoint and increasing (`top.end < next.start`, as `u32`s, for the non-empty ones). Every push of `next` keeps it
     (a split pushes the upper part, then the lower part, both inside the range it replaced), and the yield pops the top.
     State it as a predicate on `Array ScalarRange` (`Sorted`), prove `next` keeps it (P13.41's `rw [next]` and `split` on each
     case), so that the ranges the iterator turns into sequences come out in increasing order, and each sequence is made from
     a "leaf": a range no rule splits any more (not splittable by `split`, within one encoded length, not splittable by
     `splitContinuation`).
  2. `toArray_shape`: a leaf `[s, e]` (valid, ASCII-free or not) gives `.one`/`fromEncodedRange (enc s) (enc e)`. For
     `.one` the shape is trivial (`k = 0`). For longer ones: `splitContinuation r = none` says, for each of the continuation
     levels `i`, that the parts of `s` and `e` above the low `6 i` bits agree, or `s` is zero in those low bits and `e` is all
     ones there. Read it as: from the first position `k` where the encodings of `s` and `e` differ, every later position of `s`
     is `80` and of `e` is `BF`, and the positions before `k` are equal in `s` and `e`. That is `Shape`. The encoding bytes of a
     scalar value are given by `String.utf8EncodeChar` (unfold it for the three lengths); the facts needed of the masks
     `x &&& 0x3F`, `x >>> 6`, `x &&& ~~~0x3F` go in `LeangrepProofs/BitMask.lean` (see below).
  3. `toArray_first` and `toArray_last`: the first yielded leaf is the one on top of the stack with the smallest start, which
     contains `lo` by induction on the number of splits; the last contains `hi`. Equivalently, by the invariant of step 1:
     the leaves partition `[lo, hi]` in increasing order.
  4. `toArray_ordered`: two consecutive leaves `p` (of `[s, e]`) and `t` (of `[s', e']`) with `e < s'`. Let `k0` be the first
     position where `enc e` and `enc s'` differ (position 0 if the lengths differ: a longer encoding has a bigger lead byte). The
     ranges of `p` before `k0` are the bytes of `enc e` (single bytes, by `Shape`: `k0 ≤` p's own `k`, because the bytes of `e`
     after `p`'s `k` are `BF`, the maximum, so `s'`, which is larger, already differs from `e` at or before `k`), and the
     same bytes start `t`; at `k0` the end of `p`'s range is `enc e`'s byte and the start of `t`'s is `enc s'`'s, in that order.
     So `Step p t` holds with `k = k0`; the missing piece is that `t`'s ranges before `k0` are also single bytes, which is
     what the splitting at aligned boundaries gives (a leaf never straddles the point where the previous leaf stopped).
     **If that piece does not come out, the statement is still true in the run (0 of 2,718 ranges); split the task (rule 7) and
     log what was found. If a counterexample appears, rule 2.**
  5. `BitMask.lean` (P13.16 created it; `or_mask_lt` is its one lemma): facts about `UInt32` masks that `omega` and `grind` cannot
     do go there, proved by `bv_decide`, each with a guard that lists its own `._native.bv_decide.` axiom (PLAN.md rule 5); list
     the name and statement of each lemma you add under "The lemmas" in P13.21.
- Done when: `toArray_shape`, `toArray_first`, `toArray_last` and `toArray_ordered` are proved as printed, each with its axiom guard (it may list
  the `bv_decide` axioms of `BitMask.lean`, and nothing else beyond the three); `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); `LeangrepProofs/RegexSyntax/Utf8.lean` is in
  `LeangrepProofs.lean`; nothing under `Leangrep/` changes.
- Done in session 191 (one session, no split; PROGRESS.md has the numbers). The four theorems are proved as printed, each guard `[propext, Classical.choice,
  Quot.sound]` (no `bv_decide`: the mask facts of `splitContinuation` are copied by hand from the port into the proof module, and `BitMask.lean` is
  unchanged). The proof is not the plan's step 4: `Step` of two consecutive leaves comes from `step_of_leaves` (two shaped leaves, `Spans`
  of their ends, the first below the second) and the order of the leaves from a stack invariant on *points* (`Inv`: `Before` on points, so empty ranges
  need no case). Lemmas P13.43 and P13.44 can use, all in `LeangrepProofs/RegexSyntax/Utf8.lean`: `toArray_spec` (`toArray (new lo hi)` is
  `ρs.map seqOf` for leaf ranges `ρs`, pairwise `Before`, inside `[lo, hi]`, covering every scalar value of it), `LeafN`, `seqOf`, `leaf_spans`
  (`Spans`: the ranges are the bytes of the encodings of the ends), `leaf_shape`, `accepts_of_spans`, `step_of_leaves`, `encN` (the encoding as naturals;
  `encode_map`, `enc_get`, `enc_size` tie it to `enc`), `enc_lt`, `shape_core`, `next_spec` and `go_spec` (what one call of `next`, and `toArray.go`,
  do to the points of the stack). P13.43's `toArray_accepts_iff` needs the converse of `leaf_spans` (every byte string a leaf accepts is
  an encoding of a member of `[a, b]`): not proved here.

### P13.43 `[x]` The language of the sequences: `toArray_accepts_iff` and `byte_covered`
- Depends on: P13.41 and P13.42 (`Shape`, the stack invariant, the file `LeangrepProofs/RegexSyntax/Utf8.lean`).
- Written in session 184. `toArray_accepts_iff` is P13.16's printed statement: the sequences of a range accept exactly the
  UTF-8 encodings of its scalar values, and nothing else (no surrogate, no overlong form, no byte string that is a prefix of
  one: `Accepts` also tests the length, since `Utf8Sequence.matches` alone tests a prefix). `byte_covered` is the half
  `GrepRegex.nonMatchingBytes` needs (every byte of a member's encoding lies in a byte range of some sequence, so removing all
  ranges removes every byte a match can hold); it follows from `toArray_accepts_iff`.
- Run first (rule 3): suite `syntax-utf8`, session 184: `toArray_accepts_iff: 4397125 runs, 0 failures` (for every `[lo, hi]` of every
  pair of encoding borders and 1,500 random pairs: the encodings of the probes, the encoding with a byte after it, the encoding
  cut short, the encoding with its last byte moved out of the continuation range, 5 byte strings per probe), `(corner bytes of
  every sequence): 174113 runs`, `byte_covered: 306838 runs`, `decodeExact b = some c implies b = enc c: 971880 runs`, and the one-off
  `decodeExact (enc c) = some c, every scalar value` (1,112,064 values). The suite decides the right side
  `∃ c, lo ≤ c ∧ c ≤ hi ∧ b = enc c` by `decodeExact`, whose agreement with `enc` those last two lines check. Nothing to add.
- Statements, exactly (in `LeangrepProofs/RegexSyntax/Utf8.lean`, after P13.42's):
  ```lean
  /-- Both directions: the sequences of a range accept exactly the encodings of its scalar values. -/
  theorem toArray_accepts_iff (lo hi : Char) (b : ByteArray) :
      (∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ Accepts s b) ↔
        ∃ c : Char, lo ≤ c ∧ c ≤ hi ∧ b = enc c := by sorry

  /-- The half `GrepRegex.nonMatchingBytes` needs: every byte of a member's encoding lies in a
  range of a sequence, so removing all ranges removes every byte a match can hold. -/
  theorem byte_covered (lo hi c : Char) (h1 : lo ≤ c) (h2 : c ≤ hi) (b : UInt8) (hb : b ∈ String.utf8EncodeChar c) :
      ∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ ∃ r, r ∈ s.asSlice.toList ∧ r.start ≤ b ∧ b ≤ r.end := by sorry
  ```
- How (a plan, not a tried proof):
  1. The language of a stack. `Lang st c` ("`c` is a scalar value in some range of `st`"): `∃ r ∈ st.toList, r.start ≤ c.val ∧
     c.val ≤ r.end`. State `next_lang`: `next it = some (s, it') →` (for a scalar value `c`: `Lang it c ↔ enc c is accepted by s ∨
     Lang it' c`) and (every byte string `s` accepts is `enc c` for some `c` with `Lang it c`); `next it = none →` no scalar value is in
     `Lang it`. Prove it as `next_weight_lt` of P13.41 is proved: strong induction on the weight, `rw [next]`, `split`; the cases:
     - `split`: `[s, e]` is the union of `[s, D7FF]` and `[E000, e]` on scalar values (a scalar value is not in `D800..DFFF`:
       `char_valid`, P13.16).
     - an empty range: no scalar value.
     - length split and continuation split: the two parts partition the range (`s ≤ max < e`; `s ≤ s ||| m < e` and `(s ||| m) + 1`:
       the `or_mask_lt` shape, `BitMask.lean`).
     - `.one` for an ASCII range, and `fromEncodedRange (enc s) (enc e)` for a leaf: a scalar value `c` in the leaf has `enc c`
       accepted, and a byte string accepted is the encoding of one. This is the arithmetic of the three encodings (2, 3 and 4 bytes:
       `c` is `(b0 - C0) * 64 + (b1 - 80)`, and so on) together with `Shape`: with `k` the first position where `enc s` and `enc e`
       differ, the bytes before `k` are fixed, the byte at `k` runs from `enc s`'s to `enc e`'s, and the later ones are free
       (`80..BF`), and a number with those digits is between `s` and `e`. Prove it as a helper per length (`leaf2_iff`,
       `leaf3_iff`, `leaf4_iff`), each with `omega` once the bytes are named.
  2. `toArray_accepts_iff` is `next_lang` summed over the loop of `toArray.go` (induction on the weight, as P13.41's):
     `∃ s ∈ toArray, Accepts s b ↔ ∃ c, lo ≤ c ≤ hi ∧ b = enc c`; `Lang (new lo hi) c` is `lo ≤ c ≤ hi`.
  3. `byte_covered`: `b ∈ String.utf8EncodeChar c` with `c ∈ [lo, hi]`: `enc c` is accepted by some sequence `s` of `toArray` (the
     forward direction of step 2), `s.matches (enc c)` gives each range its byte (`Utf8Range.matches`, `zipIdx`, `getElem!`); `b` is one of the bytes.
  4. The mask lemmas the byte arithmetic needs go in `LeangrepProofs/BitMask.lean` by `bv_decide`, never elsewhere (the lint
     rule); list each in P13.21.
- Done when: `toArray_accepts_iff` and `byte_covered` are proved as printed, each with its axiom guard (it may list the `bv_decide` axioms
  of `BitMask.lean`, and nothing else beyond the three); `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under `Leangrep/` changes.
- Done in session 192 (one session, no split; PROGRESS.md has the numbers). Both theorems are proved as printed, each guard `[propext, Classical.choice,
  Quot.sound]` (no `bv_decide`; `BitMask.lean` unchanged, so P13.21's list has nothing new from this task). The proof is not the plan's `next_lang` induction: P13.42's
  `toArray_spec` (leaf ranges `ρs`, pairwise `Before`, inside `[lo, hi]`, covering every scalar value of it) already sums the stack, so only the language of one leaf is new:
  `leaf_fwd` (for `LeafN a b` and `a ≤ v ≤ b`, `encN v` has the length of `encN a` and every byte between those of `encN a` and `encN b`), `leaf_bwd` (numbers `x j` between those
  bytes are the bytes of some `v` in `[a, b]`; `leaf_bwd2` to `leaf_bwd4` per length, `digits2` to `digits4` rebuild the encoding of `(y0 - 192) * 64 + (y1 - 128)` and its like),
  `leaf_lang` (`Accepts (seqOf ρ) bb ↔ ∃ c, a ≤ c ≤ b ∧ bb = enc c`, by `leaf_spans`, `matches_iff`, `enc_get`, `enc_size`, `ba_ext`). No `Shape` is needed for it: `LeafN`'s three
  `/ 64`, `/ 4096`, `/ 262144` disjunctions give the byte bounds directly, and `omega` closes each length once the case split on those disjunctions is made by hand (as one
  `omega` call with the whole context it did not finish). `byte_covered` is the forward direction at `enc c` and `matches_iff` at the index of `b`.

### P13.44 `[x]` `classSequences_ordered`: the sequences of a sorted class are in the compiler's order
- Depends on: P13.42 (`toArray_ordered`, `toArray_first`, `toArray_last`, `Shape`) and P13.43; for the hypothesis `SortedU`, P13.16's
  definitions (and, where a class is built by `negate`, `sortedU_negate` of P13.39).
- Written in session 184. `GrepRegex.cUnicodeClass` feeds the forward compiler the sequences of every range of a class, one range
  after another (`classSequences`); `Utf8Compiler.add` needs consecutive sequences to differ at their first non-shared position and be
  larger there (P13.42), and Rust asserts it. Inside one range this is `toArray_ordered`; across two ranges it is the last sequence of
  the first and the first of the second. `classSequences_ordered` is P13.16's printed statement; its hypothesis `SortedU` (sorted and
  disjoint ranges) is what P13.33 to P13.39 supply (canonical sets, and the negation across the gap, which is sorted and not canonical).
  The hypothesis is needed: 3,647 of 6,000 unsorted or overlapping classes fail the order (the suite counts them).
- Run first (rule 3): suite `syntax-utf8`, session 184: `classSequences_ordered (canonical classes): 6000 runs`, `(sorted, adjacent ranges): 6000
  runs`, `(negations of canonical classes): 6000 runs`, `(negations with a D7FF|E000 pair, sorted not canonical): 654 runs`, 0 failures
  each, and `(hypothesis SortedU refused: unsorted or overlapping): 3647 classes, 0 of them are ordered`. Nothing to add.
- Statements, exactly (`classSequences` is the definition printed in P13.16):
  ```lean
  /-- The sequences `cUnicodeClass` feeds the forward compiler, in its order. -/
  def classSequences (rs : Array ClassUnicodeRange) : Array Utf8Sequence :=
    rs.foldl (init := #[]) fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray

  /-- Sorted and disjoint class ranges are enough (run: canonical, adjacent, and the results of
  `negate` with the D7FF|E000 pair). Unsorted or overlapping ranges are not (3,320 of 6,000 fail). -/
  theorem classSequences_ordered (rs : Array ClassUnicodeRange) (h : SortedU rs) : Ordered (classSequences rs) := by sorry
  ```
- How (a plan): `classSequences rs` is `rs.foldl (init := #[]) fun acc r => acc ++ (Utf8Sequences.new r.start r.end).toArray`, so by
  induction on the ranges (`Array.foldl_toList`, `List.foldl`) the array is the concatenation of `toArray`s of the ranges, in order;
  `Ordered` of a concatenation is `Ordered` of each part and `Step` at each seam (`Array.getElem_append`, the pattern of P13.3's
  `new_eq`). Parts: `toArray_ordered`. Seams: the last element of `toArray lo1 hi1` accepts `enc hi1` (`toArray_last`), the first element
  of `toArray lo2 hi2` accepts `enc lo2` (`toArray_first`), `hi1 < lo2` (`SortedU`), and one lemma about two leaves: the one P13.42's
  step 4 proves for consecutive leaves of a single range (state it there for any two leaves of increasing ranges `p` of `[s, e]`, `t` of
  `[s', e']` with `e < s'`, whether or not they are neighbours, and this task is its use); an empty `toArray` (a range with `lo > hi`
  does not occur under `SortedU`, `ValidU`) has no seam.
- Done when: `classSequences_ordered` is proved as printed, with its axiom guard; `lake build`, `lake test`, `scripts/difftest.sh`, `scripts/lint.sh` pass (the four commands; with a port change also the benchmark gate); nothing under `Leangrep/` changes.
- Done in session 193 (one session, no split; PROGRESS.md has the numbers). `classSequences_ordered` is proved as printed, guard `[propext, Classical.choice, Quot.sound]` (no `bv_decide`;
  `BitMask.lean` unchanged, so P13.21's list has nothing new from this task). The proof is not the plan's seam argument: `toArray_spec` already gives, for each range, leaf ranges inside it, so
  `classLeaves` (induction on the list of ranges, `sortedU_lt` for the order of the ranges) writes the whole `classSequences` as `ρs.map seqOf` with `ρs` pairwise `Before`, and
  `ordered_of_leaves` (the body of `toArray_ordered`, for any such `ρs`) gives `Ordered`; `toArray_first` and `toArray_last` are not used. `ValidU` is used only to get `sortedU_lt`.


### P13.21 `[x]` Remove `bv_decide`: prove the mask lemmas by hand
- Depends on: every task P13.16 wrote for UTF-8 sequences: P13.41, P13.42, P13.43 and P13.44 (P13.41 proves by hand, in the
  port, the mask facts its termination needs; its proofs are the model for this task).
- A-25 (Q-24), in the user's words: "we may use bv_decide for now, but lets make sure to add a
  step later to remove it and prove by hand". `bv_decide` gives each lemma it proves an axiom of
  its own, and every theorem that uses the lemma inherits it (rule 5's exception). This task
  ends the exception.
- The lemmas: every theorem of `LeangrepProofs/BitMask.lean`. P13.16 and the tasks it writes
  list them here as they add them (P13.42 and P13.43 will; each adds a line below, with the statement):
  - `Leangrep.Proofs.BitMask.or_mask_lt` (P13.16): `theorem or_mask_lt (x y : UInt32) (h : (x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F))
    (hxy : x ≤ y) : (x ||| 0x3F) < y`; its guard lists `or_mask_lt._native.bv_decide.ax_1_5`, and every theorem that uses
    it lists that axiom too. P13.41a (or P13.41) proves twelve mask facts by hand, `or_mask_lt_6` among them (the same statement as
    `or_mask_lt`, masks `0xFFF` and `0x3FFFF` for the other eleven), in this file: this task replaces `or_mask_lt` by `or_mask_lt_6` and
    brings every guard that lists its axiom back to the three. (Session 190: P13.41 was not split; it proved the facts in the port, generically in the mask, as `private`
    lemmas of `Leangrep/RegexSyntax/Utf8.lean` (see its "Done in session 190"), and nothing was added to `BitMask.lean`: copy them from there.
    Session 191: P13.42 added no lemma either; it copied those mask facts into `LeangrepProofs/RegexSyntax/Utf8.lean` and proves with them.)
- Do: prove each without `bv_decide`. The masks are `2^k - 1` for `k` in 6, 12, 18, so `x &&& m`
  is `x % 2^k`, `x &&& ~~~m` is `x - x % 2^k` and `x ||| m` is `x - x % 2^k + (2^k - 1)`: move
  to `Nat` with `UInt32.toNat_and`, `UInt32.toNat_or` and their like, use
  `Nat.and_two_pow_sub_one_eq_mod`, and finish with `omega`. Remove `import Std.Tactic.BVDecide`,
  the rule-5 exception in this file's "Rules for every task of this phase", and the lint rule's
  exemption for `BitMask.lean` (the word `bv_decide` is then an error anywhere in
  `LeangrepProofs`). Rewrite every guard that lists a `._native.bv_decide.` axiom.
- Done when: `grep -rn bv_decide LeangrepProofs` prints nothing; every `#guard_msgs` in
  `LeangrepProofs` lists at most `propext`, `Classical.choice`, `Quot.sound`; `lake build`
  passes; `scripts/lint.sh` prints `lint: ok`.
- Done in session 194 (one session, no split; PROGRESS.md has the numbers). `or_mask_lt` keeps its name and statement and is proved by
  hand (private `Nat` helpers copied from the proof module of P13.42, with `k = 6`); no other theorem of `LeangrepProofs` used it. Guard:
  `[propext, Classical.choice, Quot.sound]`. The import, the module doc's mention and the lint exemption are gone.

---

## Phase 18: performance, round two

Planned in session 220 from the user's request (DECISIONS.md PR-20, accepted as A-29): find where
the port is still slow, make it faster, and prove each fast path equal to the code it replaces.
PR-20 has the measurements, the candidates and the user's eleven answers; PROGRESS.md session 220
has the 54-case baseline. This section is what binds a session.

**The tasks a session may take from this file are P18.1, since session 221 P18.2a to P18.2e,
since session 222 P18.3a to P18.3c (P18.3b only with the user's answer to DECISIONS.md
Q-33), since session 223 P18.4a and P18.4b, and since A-35 P18.1b, P18.4c and P18.3b by its late
path (Q-33 answered yes), in that order.** P18.5 and P18.6 are *steps* and carry no
status marker:
the user plans each one in a session of its own, before any implementation (A-29), and that
session replaces the step's brief below by tasks with exact text and "done when" lines, as
session 221 did for P18.2 (A-30), session 222 for P18.3 (A-31) and session 223 for P18.4
(A-32). A session that finds no `[ ]`
task (in the worktree's PLAN.md for a step that is being built: see P18.2, P18.3 and P18.4) stops and
reports that the next step waits for its plan. It does not plan the step and does not start it.

The order is file order (A-29): P18.1 (measurement), P18.2 (the sink and printer path), P18.3
(the search entry), P18.4 (two needle items), P18.5 (regex compile), P18.6 (Aho-Corasick, last).
P18.3 is built after P18.2e, on the `main` it leaves (A-31): session 220 expected the two steps
to touch different trees and to run side by side, but as planned P18.3b changes
`Leangrep/Searcher/Core.lean`, a file of P18.2a, and P18.3 was measured on the tree with P18.2,
whose target cases it shares. P18.4 is built after P18.3c (A-32: it shares no file with the
steps before it, and was measured on their tree). P18.4 and P18.5 may run side by side.
Out of this round by the user's word: a semantics for the NFA with the PikeVM proved against it
(PR-20 candidate 5), which stays the next proof project.

### Rules for every step of this phase

1. **No fast path without a proof.** Every port definition a step rewrites or replaces ships
   with a theorem in `LeangrepProofs` that the new one equals the old one (as
   `Hybrid.Search.scanFwdFast_eq` did in P13.32), or equals a specification that is already
   proved about the old one (as `findAtSkip_eq` against `findAt` in P13.7). This holds also where
   the proof is not what found the speed (A-29): the proof is then the guard on the rewrite.
   A proof using matcher or sink behavior names the concrete instance or states the laws it
   needs. A control-flow equality that preserves the same actions may quantify over instances.
   For a representation change, decode to the old representation and prove equality there.
2. **Phase 13's rules apply to every theorem and every port change here**: its rules 1 to 6 and
   8 as written ("Rules for every task of this phase" under Phase 13: fixed statements, stop on a
   false statement, run before proving, no unfinished proof, an axiom guard on each named
   theorem, a theorem that stops compiling is a failing test, Lean core only), and its "Proof
   patterns that work in this toolchain".
3. **Measure the exact binaries.** Save the pre-edit binary, run the four CLAUDE.md checks,
   and apply the paired timing protocol below to every case. A case is eligible for a percentage decision when its
   pooled leangrep base **median** is at least 30 ms (A-34's floor, read on medians since A-35). An eligible case
   regresses if the candidate median exceeds 1.08 times the base median. Correct output and exit status are required on every run.
4. **Require a gain.** A task needs a candidate median strictly below 0.92 times the base median
   on at least one of its eligible predeclared targets, with no regression under rule 3. Preparation
   may pass rule 3 alone and rides with the task that uses it. Record a dropped task's results.

5. **A step is a branch** (A-29; DECISIONS.md D-019 as amended). Each of P18.2 to P18.6 is built
   in its own git worktree on its own branch, cut from the committed `main`. A fresh worktree
   lacks two gitignored things: link `reference` to the main checkout's and copy its `.lake`
   (as "Parallelism (P11.9a to P11.13)" says). The step is merged into `main` only when its table
   (rule 6) passes the same eligibility, gain and regression checks as rules 3 and 4. **It is all or
   nothing at the merge**: prerequisites that gain nothing alone (a `partial def` made total, a
   port "not used yet"), their theorems and the fast path ride together; if the fast path fails
   the gate, none of it is merged. A step may be merged with some of its tasks dropped by rule 4.
   Whether or not it is merged, its measurements and the reason are recorded in PROGRESS.md on
   `main`, and an unmerged branch is kept, not deleted. P18.1 is measurement and goes to `main`
   directly.
6. **The table.** At each merge and at phase end, use the same paired timing protocol as the
   task gate. Preserve the historical 54-case table, the first-47 and all-54 geometric means,
   and report P18.1's supplementary controls separately. Save raw samples, order, binary
   hashes and load readings in the step evidence and the tables and decision in PROGRESS.md.
7. **Trigger on the retained search.** After P18.3c compare the retained binary's mean on
   `one_every_line` to rg's mean on the same inputs. Above 5 times rg, propose a stoppable
   batched candidate scan in DECISIONS.md. Include the nonempty-pattern and line-length controls
   in its rationale. Building it requires the user's decision on the Matcher API.

8. **The phase ends** when each of the six steps is merged or dropped. There is no ratio to
   meet. The final table comes with a list of every case still above 5 times rg, each with a
   fresh profile (`scripts/bench.sh -P N CASE`) and one line saying why: the input to the next
   round.
9. **No new C and no SIMD.** The FFI policy stands as amended by A-26 (the `memchr` family
   only). A step whose plan wants more asks the user first (an open question in DECISIONS.md).

#### Paired timing and safe task rollback

For each task gate use the binary immediately before the task as A and the candidate as B.
For a merge use the current main base and the exact candidate to be merged. If main has advanced
in a way that changes either executable, integrate first and repeat the comparison on that pair.
Record the base commit, candidate commit or exact task patch (including new files), binary
hashes, named targets and corpus identity before timing.

**Since A-35 (the user's answer to Q-37; from P18.1b on).** A schedule is two nine-run batches
per binary, in the fixed order A, B, B, A. Use the same quiet host, corpus, working directory and
flags, and the harness of P18.1b (each run's output on a RAM disk). Record `uptime` before each
batch; a batch starts only with a 1-minute load under 2. Run the historical suite with
`-g -n 9 -t 300` and the supplementary suite (`--controls`) with the same settings. Save each
invocation separately. For each suite run
`python3 -I scripts/mean-table.py A1.txt,A2.txt B1.txt,B2.txt before after`. Check the case names,
18 samples per binary per case, every exit status and every output verdict before using the
table. **The decision reads medians** (`mean-table.py`'s gate reading since P18.1b; integer
nanoseconds; `m2` is twice the median of the pooled samples, exact for an even count): a case is
eligible only if `m2(A) ≥ 60,000,000` (a median of at least 30 ms); among eligible cases a
regression is `100 × m2(B) > 108 × m2(A)` and a target gain is `100 × m2(B) < 92 × m2(A)`. The
table's means and its two lines of geometric means stay as they are, for comparison with every
earlier table. Report both pair comparisons as well as the pooled result.

**One confirmation schedule** (A-35). If a schedule's only eligible regressions, in either suite,
are cases that are not the gate's targets (the task's targets at a task gate; at a merge, the
targets of the retained tasks), run exactly one more complete schedule (A, B, B, A, both suites),
decided before it runs. A case is then a regression only if it is an eligible regression in the
confirmation schedule **and** in the two schedules pooled (36 samples per binary). Rule 4's gain
must hold in the first schedule and, when a confirmation runs, in the two pooled. A target that
regresses, or no target that gains, fails the gate with no confirmation. No further schedule is
run for a gate.

**No discretionary discards** (A-35). A schedule is invalid, and is repeated whole with the
failed evidence kept, only for a mechanical reason: a row that is not `ok`, an exit status that is
not 0, an interrupted invocation, `GATE INVALID`, or a 1-minute load of 2 or more at the start of
a batch. A disturbance seen only in the samples (rg slower in one batch, one batch of a binary
slower than its other) is not a reason to repeat; the confirmation schedule is the answer to it.

For a baseline median below 30 ms, keep the samples, percent change and absolute delta in the
table and label the row informational. It contributes to the published geometric means. A task
with only such targets has no qualifying rule 4 gain. Apply the correctness checks at all
durations.

*Until A-35* (P18.1 to P18.4b, sessions 225 to 234) a schedule was two five-run batches per
binary (`-n 5`, ten samples), the decision read pooled means (`sum(A) ≥ N × 30,000,000`,
`100 × sum(B) > 108 × sum(A)`, `100 × sum(B) < 92 × sum(A)`), the run output was on the disk, and
a schedule was repeated after an identified measurement failure; those tasks' records are judged
by the rule they ran under.

Keep each candidate in a dedicated worktree based on a recorded clean commit. At a failed gate
preserve the candidate and its evidence there. Continue the next task from the pre-task commit
in a fresh worktree with the usual reference and Lake setup. Carry forward the original step baseline
binary and logs, verify their hashes, and record the failed measurement in the new branch. Use that active branch for subsequent merge instructions. Review the
full base-to-candidate diff before merge. This procedure also preserves new files and edits a
collaborator might have made during a benchmark.

### P18.1 `[x]` Seven bench cases for dense matches and word lists; the 54-case baseline

No file under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/` or `c/` changes. The seven
cases were run in session 220 on a scratch copy of `scripts/bench.sh` with exactly the two
insertions below: every one said `ok`, and the grep cells were as shown.

1. **`scripts/bench.sh`, in `grep_case`.** Directly after the line that starts
   `    compile_words_*)        gargs=(-a -F -f` insert these four lines:
   ```
       one_count_dense)        gargs=(-a -c e) ;;
       one_count_invert_dense) gargs=(-a -c -v e) ;;
       one_words_*)            gargs=(-a -c -F -f "$gen/words${1#one_words_}.txt") ;;
       one_count_matches_dense|one_only_matching_dense) gna='grep cannot count matches (-c counts lines)' ;;
   ```
2. **`scripts/bench.sh`, the case list.** Directly after the line
   `bench compile_words_10k       empty -F -f "$gen/words10k.txt"` insert these ten lines (the
   new cases come last, so the first 47 cases stay the cases of every earlier table):
   ```
   # The dense controls of P18.1 (PLAN.md Phase 18): what a matching line and a match cost when
   # there are many (one engine entry per matching line; match iteration inside a line; the invert
   # path without printing), and -F -f word lists searched, not only compiled.
   bench one_count_dense         one -c e
   bench one_count_matches_dense one --count-matches e
   bench one_only_matching_dense one -c -o '[A-Z]\w+'
   bench one_count_invert_dense  one -c -v e
   bench one_words_100           one -c -F -f "$gen/words100.txt"
   bench one_words_1k            one -c -F -f "$gen/words1k.txt"
   bench one_words_10k           one -c -F -f "$gen/words10k.txt"
   ```
   The word lists are the ones `compile_words_*` already use; nothing in `.lake/bench/gen/` is
   remade.
3. **See them run.** `bash -n scripts/bench.sh`, then
   `scripts/bench.sh -g -n 5 -t 300 one_count_ one_only_matching_dense one_words_`. Seven case
   rows, each with `ok` in the `output` column. Session 220 saw (best of five, ms; rg, then
   leangrep at `e40cf48`): `one_count_dense` 12, 128; `one_count_matches_dense` 29, 902;
   `one_only_matching_dense` 64, 1,133; `one_count_invert_dense` 18, 262; `one_words_100` 32, 154;
   `one_words_1k` 48, 142; `one_words_10k` 53, 388. The grep cells: a time for
   `one_count_dense`, `one_count_invert_dense` and the three `one_words_*`; `n/a` for the two
   match counts. A `DIFF` anywhere means the insertion was mistyped: fix it, do not go on.
   Note that the prefix `one_only_matching` now selects three cases, not two.
4. **`TESTING.md` section 6**, three edits.
   - In the bullet "**Cases**", after its last sentence (it ends "`compile_words_*` (many roots,
     many ignore rules, `-F -f` lists on an empty file)."), add: "The dense controls of P18.1 come
     last: `one_count_dense` (`-c e`: 24% of the lines match, one engine entry for each),
     `one_count_matches_dense` (`--count-matches e`: 746,226 matches, the iteration inside a
     line), `one_only_matching_dense` (`-c -o '[A-Z]\w+'`, which rg counts as matches: 322,147,
     the same iteration through the lazy DFA), `one_count_invert_dense` (`-c -v e`: the invert
     path without printing), and `one_words_100`, `one_words_1k`, `one_words_10k` (the `-F -f`
     word lists searched in `one.txt`; `compile_words_*` only compile them). They stand after the
     47 earlier cases, which `scripts/mean-table.py` also averages on their own."
   - In the bullet that starts "**A cell holds a time only if grep's stdout and exit code are
     exactly rg's**", extend the list of `n/a` reasons "(`--files`, `walk_*`, `json_*`, `-r`
     replacement, `-U`; ..." with "a count of matches, `--count-matches` or `-c -o` (grep's `-c`
     counts lines)".
   - In the last bullet of the section (it starts "The baseline and its profiles are in
     PROGRESS.md (session 118)"), add: "The 54-case baseline of Phase 18 is in the session of
     P18.1."
5. **The baseline.** Collect this after implementing steps 6 and 7. On a quiet machine (`uptime` before the run, load under 2):
   `scripts/bench.sh -g -n 5 -t 300 > <scratchpad>/BASE.txt`, then
   `python3 -I scripts/mean-table.py <scratchpad>/BASE.txt <scratchpad>/BASE.txt base base`
   (the same file twice: the change column is `+0.0%`, the other columns are the baseline).
   Copy the whole table and its two lines of geometric means into PROGRESS.md, with the
   `uptime` line and the sha256 of `.lake/build/bin/leangrep`. Session 220's run of the same
   cases is in its PROGRESS.md entry, for comparison: a mean that differs from it by more than
   8% on a case whose reference mean is at least 30 ms is worth a second run before it is recorded.
6. **Extend the harness before using it for a gate.** Keep the default 54 cases in their
   existing order. Add an opt-in supplementary suite (`--controls`) with three checked rows:
   `-c .` on a deterministic 1 MiB ASCII file of 65,536 lines of 15 letters plus LF;
   the same command on 256 lines of 4,095 letters plus LF; and
   `-c -w -F -f words100.txt` on the existing mixed-text `one.txt` (use the generated list's
   absolute path). Both synthetic files have identical byte counts and every line matches.
   Keep these controls in the no-regression gate, outside the historical geometric means.
   Record their baselines alongside the 54-row table. A `-n 1` smoke run must match rg on all three.
7. Preserve fractional milliseconds from the harness's nanosecond clock through its raw run
   lists and the mean-table reader. Accept old integer logs. Retain full nanosecond resolution in the raw data. Check a fractional sample that
   straddles the 8% threshold after whole-ms rounding. Check that 10 → 11 ms and
   29.999 → 33 ms are informational, 30 → 32.4 ms is exactly at the tolerance, 30 → 33 ms
   regresses, and a target at 30 → 27 ms qualifies. Distinguish informational rows from
   eligible regressions in the Phase 18 report. Give each invocation private output, oracle, RSS and profile paths. Serialize
   corpus generation with a lock outside the directory being initialized, publish a completed
   corpus atomically, and keep active output outside any tree regenerated on startup. Start two
   single-case runs against an uninitialized scratch corpus and verify both outputs independently.
   Document the option, precision and output locations in TESTING.md.

- Done when: `scripts/bench.sh -n 1 -t 300 one_count_ one_only_matching_dense one_words_` prints
  seven case rows and each says `ok`; steps 6 and 7 pass, including three supplementary rows with `ok`; `scripts/bench.sh -n 1 -t 300 > <scratchpad>/all.txt; echo $?`
  prints 0 and then `/usr/bin/grep -c ' ok$' <scratchpad>/all.txt` prints 54 (run so in session
  220 on the scratch copy: 0 and 54); `git status --porcelain` lists only `scripts/bench.sh`, `scripts/mean-table.py`, `TESTING.md`,
  `PLAN.md`, `PROGRESS.md` and `PORT_MAP.md`; `sha256sum .lake/build/bin/leangrep` after
  `lake build` is unchanged from before the session (no port change); PROGRESS.md holds the
  54-row table with both lines of geometric means; `lake build`, `lake test`,
  `scripts/difftest.sh` and `scripts/lint.sh` pass as before.

### P18.1b `[ ]` The timing protocol of A-35: nine runs, medians, a RAM disk, and a null test

- Depends on: P18.1 (`[x]`), P18.4b (`[x]`), DECISIONS.md A-35. Runs on `main` directly
  (measurement, as P18.1). No file under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`
  or `c/` changes.
- Files: `scripts/bench.sh`, `scripts/mean-table.py`, `TESTING.md` (section 6), `CLAUDE.md` (the
  row of `scripts/bench.sh` in "Build and test"), `PLAN.md` (this marker), `PROGRESS.md`.
1. **The RAM disk.** In `scripts/bench.sh` the per-invocation directory (`work`, until now
   `$BENCH_DIR.runs/run.XXXXXX`) is made under `$BENCH_RUNS`, default
   `/dev/shm/leangrep-bench-$(id -u)`, created if absent. The script exits 2 with a message when
   `stat -f -c %T` of that directory is not `tmpfs`. Every run's output, rg's reference output and
   the RSS files go there, and it is removed on exit. Profiles (`-p`, `-P N`) go to a directory on
   the disk, `$BENCH_DIR.runs/prof.XXXXXX`, kept, whose path the header prints as before. The header
   prints the run directory and its file system type (`runs dir: ... (tmpfs)`). Nothing else
   changes: the 54 cases and their order, the row format, `--controls`, the corpus and its lock.
2. **Medians in the gate reading.** In `scripts/mean-table.py` the gate reading (the section after
   the geometric means) decides on medians, as "Paired timing" says since A-35: for each case
   `m2(X)` is twice the median of the pooled leangrep samples of X in integer nanoseconds (the two
   middle samples summed for an even count, twice the middle one for an odd count); eligible iff
   `m2(A) ≥ 60,000,000`; regression iff `100 × m2(B) > 108 × m2(A)`; gain iff
   `100 × m2(B) < 92 × m2(A)`. It prints each eligible case's medians of A and B (ms, three
   decimals), the percent change and the verdict; each informational case's medians, percent and
   absolute delta; and the words "decision on medians (A-35)". The checks (the same N per case in
   A and B, every verdict `ok`, `GATE INVALID` and exit 1) stay. The Markdown table, its mean
   columns, the two lines of geometric means and the line "Cases more than 8% slower on the mean"
   stay as they are: on `/home/semar/.cache/leangrep-baselines/phase18-p18.4/runs/BASE.txt` and
   `NEWA.txt` the output up to and including that line is byte for byte the current script's.
3. **The self-test** (`--self-test`) checks the boundaries on medians (10 → 11 ms and
   29.999 → 33 ms informational; 30 → 32.4 ms at the tolerance, not a regression;
   30 → 32.400001 ms a regression; 30 → 33 ms a regression; 30 → 27 ms a gain; 30 → 27.6 ms at
   the tolerance), an even count (the median of 18 samples is the mean of the two middle ones,
   exact), a case whose mean is at least 30 ms and whose median is below it (informational), and a
   case with two modes: A seven samples of 450 ms and two of 650, B five of 450 and four of 650 —
   the means differ by +9.0% (a regression on means), the medians are equal (within). All pass and
   it exits 0; a failure exits 1.
4. **Documents.** `-n` keeps its default of 3; the protocol's commands say `-n 9`. `TESTING.md`
   section 6: `$BENCH_RUNS` and the tmpfs requirement, the median gate reading, and a pointer to
   PLAN.md "Paired timing" for nine runs, the confirmation schedule and the mechanical-only
   discards. `CLAUDE.md`, the row of `scripts/bench.sh` in "Build and test": the usage
   `scripts/bench.sh [--controls] [-n RUNS] [-t SECS] [-g] [-p | -P N] [CASE...]`, and `BENCH_DIR`
   and `BENCH_RUNS` named in its "Does" cell.
5. **The null test** (A-35: the protocol is checked before a gate uses it). Copy main's built
   binary to two files, `nullA` and `nullB`, in the task's evidence directory (identical sha256).
   Run one complete schedule as "Paired timing" says (A1, B1, B2, A2; each batch the historical
   suite `-g -n 9 -t 300` and `--controls` with the same flags; `uptime` before each batch, a
   1-minute load under 2), then `mean-table.py` on the pooled files and on each pair, both suites.
   Expected: no eligible regression and no eligible gain on either suite, pooled. Record the result
   whatever it is. If the pooled reading shows an eligible regression or gain, this task is not
   done: stop and report it with the per-batch samples of each such case (the user hears it before
   any gate uses the protocol, A-35). Do not run a second null schedule.
- Done when: `bash -n scripts/bench.sh`; `python3 -I scripts/mean-table.py --self-test` exits 0
  with the checks of step 3; the header of `scripts/bench.sh -n 1 -t 300 one_miss` shows the run
  directory on `tmpfs`; `BENCH_RUNS=<a directory on the disk> scripts/bench.sh -n 1 one_miss` exits
  2 with the message; `scripts/bench.sh -n 1 -t 300 > all.txt; echo $?` prints 0 and
  `/usr/bin/grep -c ' ok$' all.txt` 54; `scripts/bench.sh --controls -n 1 -t 300` three rows `ok`;
  step 2's old-log identity holds; the null test shows no eligible regression and no eligible gain,
  pooled, on both suites; `git status --porcelain` lists only this task's files; `sha256sum
  .lake/build/bin/leangrep` after `lake build` is unchanged (`43538b2d89d10579...`); `lake build`,
  `lake test`, `scripts/difftest.sh` and `scripts/lint.sh` pass as before (441 jobs; 74 summary
  lines, 732,437 passed, 0 failed, 25,968 skipped; `difftest-selftest: 26 passed, 0 failed`,
  `difftest: 2838 passed, 0 failed`; `lint: ok`); PROGRESS.md has the null test's tables, its
  pair readings and its `uptime` lines.

### P18.2 The sink and printer path (a step of five tasks: P18.2a to P18.2e)

Planned in session 221 from session 220's brief (PR-20 candidate 2; DECISIONS.md A-30 has the
request and the readings). The measurements came first: a detached worktree at `c94091c` with
P18.1's two insertions in `scripts/bench.sh`, each variant built by `lake build leangrep` and timed
by `scripts/bench.sh -n 5 -t 300`, every row `ok`. PROGRESS.md session 221 has the runs. The files
are kept in `/home/semar/.cache/leangrep-baselines/phase18-p18.2/` (`plan/` the text below as files
and patches, `runs/` the outputs, `bin/` the binaries): evidence, not a dependency. The tasks need
only this file.

**What the measurements found.**

1. **A call the compiler does not inline costs three allocations.** `CoreM` is
   `StateT (Core M Cache S) (ExceptT SinkError m)`. A function in it returns its result and the
   core as a pair inside an `Except.ok` inside the monad's own result: in `IO` that is three
   objects allocated and freed for each call (read in the generated C of `incrementCount`). One
   sunk line made eight such calls in the searcher (`incrementCount`, `binaryStop`,
   `sinkBreakContext`, `countLines`, `callSink`, `sinkMatched`, `LineStep.next`, `nextMatch`) and
   about fifteen in the standard printer, whose `W` is `StateT CounterWriter (Except String)`
   (`write`, `writeSpec`, and each `PreludeWriter` method). Counted with a breakpoint on
   `lean_alloc_small_object_core` (gdb, the first 200,000 bytes of `one.txt`, the 50,280
   allocations of a run with no match subtracted): 52 for a printed `-n -v` line, 43 for a line
   that matches `-c e`, 35 for a match of `--count-matches e`.
2. **The search does not know its sink.** `SearchWorker.search` passes `searchWith` a `fun` that
   is polymorphic in the sink (`{S : Type} → [Sink S IO] → S → ...`). The compiler compiles that
   `fun` once, for a sink it does not know, so every sink event is a call through a closure of
   the instance (`lean_apply_4` in the profiles) and no part of a sink can be inlined into the
   search loop. `@[inline]` or `@[specialize]` on `searchWith` alone changes nothing (built and
   timed: the same times); a definition with `@[specialize]` in place of the `fun` does (P18.2b).
3. **`trimLineTerminator` copies the buffer to read one byte.** It tests
   `lineterm.isSuffix (buf.extract line.start line.end)`, and `findIterAtInContext` and
   `Replacer.replaceAll` call it with the range `0..range.end`: for every line whose matches are
   looked at (`--count-matches`, `-c -o`, `--json`, `-r`, colour) the buffer from its start to
   the line's end is copied, 32 KiB on average with the 64 KiB buffer, to compare its last byte
   (PROGRESS.md "Sub-slice copies" named it in session 129).

**What the step does.** P18.2a, P18.2b and P18.2c add compiler attributes (`@[inline]`,
`@[specialize]`); P18.2b also adds the two definitions of finding 2. P18.2d replaces the test of
finding 3 by one that reads the byte in place. P18.2e is the step's table and the merge. Best of
five, ms, session 221 (two passes of each binary, the better one; `uptime` load 1.2 to 1.6):

| case | rg | `main` | after a | after b | after c | after d | a | b | c | d | the step | after d ÷ rg |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| tree_literal | 13 | 40 | 40 | 38 | 39 | 38 | +0.0% | -5.0% | +2.6% | -2.6% | -5.0% | 2.9x |
| tree_literal_pipe | 13 | 39 | 39 | 37 | 37 | 37 | +0.0% | -5.1% | +0.0% | +0.0% | -5.1% | 2.8x |
| tree_literal_casei | 14 | 48 | 48 | 47 | 47 | 47 | +0.0% | -2.1% | +0.0% | +0.0% | -2.1% | 3.4x |
| one_literal | 6 | 10 | 10 | 10 | 10 | 10 | +0.0% | +0.0% | +0.0% | +0.0% | +0.0% | 1.7x |
| one_literal_casei | 6 | 20 | 19 | 19 | 19 | 19 | -5.0% | +0.0% | +0.0% | +0.0% | -5.0% | 3.2x |
| one_literal_word | 6 | 16 | 15 | 16 | 16 | 16 | -6.2% | +6.7% | +0.0% | +0.0% | +0.0% | 2.7x |
| one_dense | 8 | 33 | 30 | 29 | 28 | 28 | -9.1% | -3.3% | -3.4% | +0.0% | -15.2% | 3.5x |
| one_invert | 73 | 804 | 648 | 570 | 453 | 444 | -19.4% | -12.0% | -20.5% | -2.0% | -44.8% | 6.1x |
| one_every_line | 30 | 695 | 539 | 486 | 488 | 495 | -22.4% | -9.8% | +0.4% | +1.4% | -28.8% | 16.5x |
| one_only_matching | 11 | 48 | 48 | 41 | 41 | 39 | +0.0% | -14.6% | +0.0% | -4.9% | -18.8% | 3.5x |
| one_multiline | 11 | 21 | 21 | 20 | 21 | 20 | +0.0% | -4.8% | +5.0% | -4.8% | -4.8% | 1.8x |
| ml_dense_1m | 7 | 74 | 72 | 32 | 32 | 32 | -2.7% | -55.6% | +0.0% | +0.0% | -56.8% | 4.6x |
| ml_dense_4m | 14 | 276 | 262 | 104 | 106 | 103 | -5.1% | -60.3% | +1.9% | -2.8% | -62.7% | 7.4x |
| out_invert_2m | 11 | 68 | 58 | 53 | 42 | 42 | -14.7% | -8.6% | -20.8% | +0.0% | -38.2% | 3.8x |
| out_invert_8m | 49 | 582 | 477 | 431 | 319 | 315 | -18.0% | -9.6% | -26.0% | -1.3% | -45.9% | 6.4x |
| json_invert_2m | 51 | 211 | 197 | 165 | 164 | 137 | -6.6% | -16.2% | -0.6% | -16.5% | -35.1% | 2.7x |
| json_invert_8m | 438 | 1998 | 1859 | 1524 | 1526 | 1266 | -7.0% | -18.0% | +0.1% | -17.0% | -36.6% | 2.9x |
| one_only_matching_count | 10 | 19 | 18 | 18 | 18 | 18 | -5.3% | +0.0% | +0.0% | +0.0% | -5.3% | 1.8x |
| one_dense_captures | 9 | 160 | 151 | 118 | 114 | 105 | -5.6% | -21.9% | -3.4% | -7.9% | -34.4% | 11.7x |
| one_count_dense | 12 | 127 | 89 | 77 | 79 | 80 | -29.9% | -13.5% | +2.6% | +1.3% | -37.0% | 6.7x |
| one_count_matches_dense | 28 | 888 | 845 | 442 | 444 | 357 | -4.8% | -47.7% | +0.5% | -19.6% | -59.8% | 12.8x |
| one_only_matching_dense | 61 | 1094 | 1045 | 764 | 769 | 693 | -4.5% | -26.9% | +0.7% | -9.9% | -36.7% | 11.4x |
| one_count_invert_dense | 16 | 256 | 171 | 143 | 142 | 143 | -33.2% | -16.4% | -0.7% | +0.7% | -44.1% | 8.9x |

The columns a to d are each task against the binary before it; "the step" is `main` against the
last. Small allocations for one printed `-n -v` line, one line that matches `-c e` and one match
of `--count-matches e` (counted as in finding 1): 52.0, 42.9 and 35.2 on `main`; 39.0, 26.9 and
30.8 after P18.2a; 38.0, 28.9 and 22.1 after P18.2b; 24.0, 28.9 and 22.1 after P18.2c and after
P18.2d. All 54 cases, `main` against the binary after P18.2d, means of five (`-g -n 5`, the table
of rule 6; PROGRESS.md session 221 has it): after ÷ before 0.850 on the geometric mean (0.876
over the first 47 cases), after ÷ rg 3.48x (3.15x over the first 47; 4.11x and 3.61x before), no
case more than 8% slower.

**Rule 1 in this step** (the reading of A-30; the user has not confirmed it in so many words,
DECISIONS.md Q-30). An attribute changes no definition: the term Lean's kernel holds for
`sinkMatched` is the same with and without `@[inline]`, only the compiled code differs. So
P18.2a and P18.2c rewrite and replace nothing, rule 1 asks no theorem of them, and their guard is
that `LeangrepProofs` still compiles (`LineStep.next_spec` is about a definition P18.2a marks)
and that the four commands pass. P18.2b adds two definitions: each ships with the theorem that it
is the `fun` it replaces (an equation between `IO` actions, proved by `rfl`). P18.2d rewrites
`trimLineTerminator`: it ships with `isSuffixRange_eq` and `trimLineTerminator_eq`.

**What the step leaves out, with the measurement** (DECISIONS.md PR-21 has these as a proposal;
nothing here waits for it).
- *The stdout block buffer.* `Cli.blockBuf` is an `IO.Ref` made by `initialize`. Such a
  reference is a persistent object, so the runtime marks every value stored in it as shared
  between threads (`lean_mark_mt` in the profiles), and such a value is never updated in place:
  `blockBuf.modify (· ++ buf)` copies the pending block, up to 8 KiB, on every write. With every
  write handed to libc's buffer instead (a measurement, not a design): `one_invert` 481 to 449 ms
  (-6.7%), `out_invert_8m` 349 to 322 (-7.7%), on a build with the printer's attributes. That
  is under rule 4's 8%; it is I/O, where no theorem can be stated; and it moves the write at
  which an error surfaces.
- *`DrainSink` drains after every event.* With the printer's attributes (session 221's variant
  c1, P18.2c's binary but for five attributes), `DrainSink.step` is 26.0% inclusive of
  `one_invert` (1,429 samples, 3 runs), `StandardStream.write` 18.0%. Draining less often changes
  when output reaches stdout and what a failed search has written.
- *The haystack copy of `findIterAtInContext`* (`bytes.extract 0 m.end`, the second copy of
  finding 3). Rust slices `&bytes[..range.end]` so that look-ahead cannot see the terminator; a
  search without the copy needs an end bound in `Input` beside `haystackStart`, which changes
  `Matcher`'s `Api`.
- *A byte-level fast path for `StandardSink.matched`* (the "stronger form" of session 220's
  brief). After P18.2c a printed line still makes 24 small allocations (the `SinkMatch`, the
  `Sunk` and its copy of the line, the `StandardImpl`, the `PreludeWriter`, the decimal string
  and its bytes, the results of `matched`, `withWriter` and `DrainSink.step`). Not prototyped.

**The step's worktree and where its records go** (rule 5). Do this once, in the session that
takes P18.2a, with `main` clean and P18.1 `[x]`. Every line is run from the main checkout (the
repository root) and names the worktree by its path; none depends on a `cd` before it (the block
ran as printed in session 221, with a scratch path and `--detach` in place of `-b p18.2`):
```
git worktree add -b p18.2 ../leangrep-p18.2 main
ln -s "$PWD/reference" ../leangrep-p18.2/reference
cp -a .lake ../leangrep-p18.2/.lake
mkdir -p ../leangrep-p18.2/.lake/p18.2
(cd ../leangrep-p18.2 && lake build && sha256sum .lake/build/bin/leangrep)
(cd ../leangrep-p18.2 && cp .lake/build/bin/leangrep .lake/p18.2/base && git status --porcelain)
```
`lake build` there rebuilds nothing, the sha256 is the one of `main`'s binary (PROGRESS.md, the
session of P18.1; `2ffda6f051baf479...` if no port change came between), and `git status` prints
nothing (`reference` and `.lake` are ignored). `.lake/p18.2/` is not tracked and is not a session
scratchpad: it keeps the base binary and the gate outputs from one session of the step to the
next.
- **Every command of P18.2a to P18.2d runs in the worktree: write it as
  `cd ../leangrep-p18.2 && COMMAND`, in one call.** A shell that starts each call in the main
  checkout (an agent's does) runs a bare `lake test` on `main`, where it passes on the unchanged
  tree and proves nothing. The paths the tasks print (`.lake/p18.2/...`, `Leangrep/...`,
  `scripts/bench.sh`) are relative to the worktree. Edit the files of
  `../leangrep-p18.2/`, never those of the main checkout: before each of the four commands,
  `cd ../leangrep-p18.2 && git status --porcelain` lists the task's files, and
  `git status --porcelain` in the main checkout lists none.
- **Every commit of those tasks goes to the worktree's branch `p18.2`**: the port change, the
  `[x]` in PLAN.md, the PROGRESS.md entry (numbered as the next session in the worktree),
  PORT_MAP.md. Nothing of them goes to `main` before P18.2e. Do not push.
- **A session that looks for the step's next task reads PLAN.md in the worktree**
  (`git worktree list` shows `../leangrep-p18.2` once it exists): on `main` the markers of
  P18.2a to P18.2d stay `[ ]` until P18.2e.
- The tasks run in file order, each on the binary of the one before. P18.2a to P18.2d each need
  P18.1 (the gate runs its cases) and the task before.

**Task gate (rules 3 and 4).** Before editing, save the built binary as
`.lake/p18.2/before-X` (X is the task letter). After the four checks, use that binary
and the candidate in the phase's paired timing protocol. Use the targets named in the task and
the safe rollback procedure above if the gate fails.

- **What session 221 ran and what it derived.** Each task's table below has the 23 cases that
  session timed for it; the other 31 were timed only for the whole step (the 54-case table of
  PROGRESS.md session 221: none more than 8% slower on the mean). The four commands ran on the
  tree after P18.2d only: the job counts and test totals printed for P18.2a to P18.2c are derived
  from that run (a proof module is one job more; P18.2d's check is four passes more).
- **Scaling** (a theorem does not see a copy that should not be there): in the new run,
  `out_invert_8m` is under 10 times `out_invert_2m` (it prints 10.3 times the lines; 7.5 times in
  session 221) and `ml_dense_4m` under 5 times `ml_dense_1m` (3.2 times in session 221).
- Record in PROGRESS.md: the paired timing tables, load readings and both binary hashes.

### P18.2a `[x]` The search loop's small helpers are inlined (attributes only)
- Depends on: P18.1. First do "The step's worktree" above.
- Files: `Leangrep/Searcher/Core.lean`, `Leangrep/Searcher/Lines.lean`,
  `Leangrep/Searcher/Glue.lean`. No file under `LeangrepProofs/` or `Tests/` changes; no theorem
  (rule 1 in this step).
- The change: 19 new lines, each holding exactly `@[inline]`, each directly above one of the
  lines below. Every line below starts in column 0 and occurs once in its file as printed
  (`/usr/bin/grep -c -x -F -- 'LINE' FILE` prints 1 for each: run it before editing). Where the
  definition has a doc comment, the new line stands between the comment and the definition. Do
  not change the lines themselves.

  `Leangrep/Searcher/Core.lean` (14):
  ```lean
  def config (self : Core M Cache S) : Config := self.searcher.config
  def hasExceededMatchLimit (self : Core M Cache S) : Bool :=
  private def callSink (f : S → Searcher → m (Except SinkError (α × S))) : CoreM M Cache S m α :=
  private def callMatcher (f : M → Cache → Cache × Except MErr α) : CoreM M Cache S m α :=
  def setPos (pos : Nat) : CoreM M Cache S m Unit := modify ({ · with pos })
  def incrementCount : CoreM M Cache S m Unit := modify fun c => { c with count := c.count + 1 }
  private def isMatch (line : ByteArray) : CoreM M Cache S m Bool := do
  private def shortestMatch (slice : ByteArray) : CoreM M Cache S m (Option Nat) := do
  def find (slice : ByteArray) (start : Nat) : CoreM M Cache S m (Option Match) := do
  private def countLines (buf : ByteArray) (upto : Nat) : CoreM M Cache S m Unit := modify fun c =>
  private def binaryStop (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  private def sinkBreakContext (startOfLine : Nat) : CoreM M Cache S m Bool := do
  private def sinkMatched (buf : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  private def sinkContext (buf : ByteArray) (range : Match) (kind : SinkContextKind) :
  ```
  `Leangrep/Searcher/Lines.lean` (2):
  ```lean
  def next (self : LineStep) (bytes : ByteArray) : Option ((Nat × Nat) × LineStep) :=
  def nextMatch (self : LineStep) (bytes : ByteArray) : Option (Matcher.Match × LineStep) :=
  ```
  `Leangrep/Searcher/Glue.lean` (3, all in `namespace MultiLine`):
  ```lean
  private def sinkMatched (slice : ByteArray) (range : Match) : CoreM M Cache S m Bool := do
  private def find (slice : ByteArray) : CoreM M Cache S m (Option Match) := do
  private def advance (slice : ByteArray) (range : Match) : CoreM M Cache S m Unit := do
  ```
  So `callSink`, for one, becomes:
  ```lean
  /-- Call a sink method and keep the sink's new value. The core is taken apart first, so that
  nothing else holds the sink while the method runs: a printer's sink would otherwise copy all of
  its output on every call. -/
  @[inline]
  private def callSink (f : S → Searcher → m (Except SinkError (α × S))) : CoreM M Cache S m α :=
  ```
- The module header (CLAUDE.md rule 5; a comment). In `Leangrep/Searcher/Core.lean`, add this
  bullet as the last of "Deliberate differences from Rust:", directly above the header's closing
  `-/`:
  ```
  - `@[inline]` (P18.2a) on the small functions of one line's path: `config`,
    `hasExceededMatchLimit`, `callSink`, `callMatcher`, `setPos`, `incrementCount`, `isMatch`,
    `shortestMatch`, `find`, `countLines`, `binaryStop`, `sinkBreakContext`, `sinkMatched`,
    `sinkContext`. A function in `CoreM` that is called, not inlined, returns its result and the
    core as a pair in an `Except` in the monad's result: three objects for each call, eight calls
    for each sunk line. Inlined, the compiler removes them. No definition changes.
  ```
- Check the edit: `/usr/bin/grep -c -x '@\[inline\]' Leangrep/Searcher/Core.lean` prints 14,
  the same for `Leangrep/Searcher/Lines.lean` 2 and for `Leangrep/Searcher/Glue.lean` 3 (each
  prints 0 before); `git diff --stat` lists the three files with 19 + 6 insertions and no
  deletion.
- The four commands. Expected: `lake build` "Build completed successfully (439 jobs)" (every
  proof compiles: `LineStep.next_spec` is about a definition this task marks); `lake test` 74
  summary lines that sum to 732,433 passed, 0 failed, 25,968 skipped, as before the task;
  `scripts/difftest.sh`
  `difftest-selftest: 26 passed, 0 failed` and `difftest: 2838 passed, 0 failed`;
  `scripts/lint.sh` `lint: ok`.
- The gate (the step's gate, `X` = `a`). Target cases: `one_invert`, `out_invert_2m`,
  `out_invert_8m`, `one_count_dense`, `one_count_invert_dense`, `one_every_line`. Session 221 saw
  (best of five, ms, the better of two passes; base sha256 `2ffda6f051baf479`, new
  `fe12ef1984f5a1dd`. The build is reproducible on this machine: session 221 built each task twice
  and got the same binary. So a binary with another sha256 than the one a task's gate prints was
  built from another text or toolchain: compare `git diff` with the task before running the
  gate):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_literal | 40 | 40 | +0.0% |
  | tree_literal_pipe | 39 | 39 | +0.0% |
  | tree_literal_casei | 48 | 48 | +0.0% |
  | one_literal | 10 | 10 | +0.0% |
  | one_literal_casei | 20 | 19 | -5.0% |
  | one_literal_word | 16 | 15 | -6.2% |
  | one_dense | 33 | 30 | -9.1% |
  | one_invert | 804 | 648 | -19.4% |
  | one_every_line | 695 | 539 | -22.4% |
  | one_only_matching | 48 | 48 | +0.0% |
  | one_multiline | 21 | 21 | +0.0% |
  | ml_dense_1m | 74 | 72 | -2.7% |
  | ml_dense_4m | 276 | 262 | -5.1% |
  | out_invert_2m | 68 | 58 | -14.7% |
  | out_invert_8m | 582 | 477 | -18.0% |
  | json_invert_2m | 211 | 197 | -6.6% |
  | json_invert_8m | 1998 | 1859 | -7.0% |
  | one_only_matching_count | 19 | 18 | -5.3% |
  | one_dense_captures | 160 | 151 | -5.6% |
  | one_count_dense | 127 | 89 | -29.9% |
  | one_count_matches_dense | 888 | 845 | -4.8% |
  | one_only_matching_dense | 1094 | 1045 | -4.5% |
  | one_count_invert_dense | 256 | 171 | -33.2% |

  Record a failed gate under rules 3 and 4 even if the generated code matches the prototype.
- Done when: the three counts are 14, 2 and 3; the four commands pass with the numbers above;
  rules 3 and 4 and the two scaling checks pass; the header
  bullet is in `Core.lean`; PROGRESS.md (on the branch) has both gate tables. PORT_MAP.md: add
  `P18.2a` to the task column of the `searcher/core.rs`, `lines.rs` and `searcher/glue.rs` rows.

### P18.2b `[x]` The search is compiled once for each printer's sink (two definitions, two theorems)
- Depends on: P18.2a.
- Files: `Leangrep/Core/Search.lean`; new `LeangrepProofs/Core/Search.lean`; `LeangrepProofs.lean`
  (one import). `Tests/` does not change: `Tests/SearchWorker.lean` and
  `Tests/SearchWorkerLazy.lean` call `searchWith` with closures of their own, and `searchWith`
  keeps its type and its body.
- Check the generated file and stdin entry points for Standard, Summary and JSON sinks. Record
  direct calls versus generic dispatch and the before/after executable text size. Time one
  equivalent file and stdin workload and check their outputs against rg on each input mode.
  The wrapper equalities cover the actions supplied to the dispatcher.
- Why two definitions and not an attribute (finding 2; the explanation is session 221's reading
  of the generated C and of four builds, not of the compiler's sources). The compiler specialises
  a function for a class instance when it sees the function applied to that instance. `search` applies
  `searchWith` to a `fun {S} [Sink S IO] sink cache lineBuffer => ...`; the compiler lifts that
  `fun` out and compiles its body for an unknown `S`, once, before `searchWith`'s three branches
  could name the sink. A definition with `@[specialize]` is kept generic instead, and with
  `searchWith` inlined into `search` each branch applies it to its own sink: three copies of the
  whole search (six with stdin), in which `Sink.matched` is a direct call. Session 221 built three
  other forms that left the times unchanged: `@[inline]` on `searchWith`, `@[specialize]` on it,
  and `@[inline]` on it with a `@[specialize]` helper around its call of `run`.
- Step 1, the two definitions. In `Leangrep/Core/Search.lean`, inside `namespace SearchWorker`,
  directly above the line ``/-- Rust's `{:?}` of the searcher's `BinaryDetection`: `BinaryDetection(Convert(0))`. -/``,
  insert (they compiled as printed):
  ```lean
  /-- The search of a file, in the shape `searchWith` runs it. A definition of its own, and
  `@[specialize]`, so that its body stays generic in the sink until `search` (with `searchWith`
  inlined into it) names the printer's sink: the compiler then makes one copy of the whole search
  for each of the three sinks, and a sink event is a direct call (PLAN.md P18.2b). A `fun` at the
  call is compiled once, for an unknown sink. -/
  @[specialize] def searchPathOn (searcher : Searcher) (matcher : PatternMatcher) (path : String)
      {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
      (lineBuffer : Searcher.LineBuffer) :
      IO (Except Searcher.SinkError (S × Searcher.LineBuffer × PatternCache)) :=
    searcher.searchPath matcher cache path sink lineBuffer

  /-- The search of stdin, in the shape `searchWith` runs it (see `searchPathOn`). -/
  @[specialize] def searchStdinOn (searcher : Searcher) (matcher : PatternMatcher)
      {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
      (lineBuffer : Searcher.LineBuffer) :
      IO (Except Searcher.SinkError (S × Searcher.LineBuffer × PatternCache)) :=
    searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer
  ```
  `lake build` passes, and the binary does what it did: nothing calls them yet.
- Step 2, the theorems. New file `LeangrepProofs/Core/Search.lean`, whole (it compiled as
  printed, guards included); in `LeangrepProofs.lean` add the line
  `import LeangrepProofs.Core.Search` directly below `import LeangrepProofs.BitMask`. **No
  run-first check goes with them** (Phase 13's rule 3 and TESTING.md section 7 ask one of every
  proved statement): each is an equation between two `IO` actions that holds by unfolding a
  definition, and running both sides would compare two runs of the same search. Do not add one
  (A-30):
  ```lean
  import Leangrep.Core.Search

  /-!
  # Proofs about `Leangrep/Core/Search.lean` (PLAN.md P18.2b)

  `SearchWorker.search` hands `searchWith` the search to run. It used to hand it a `fun`; it now
  hands it `searchPathOn` or `searchStdinOn`, two definitions that exist so that the compiler makes
  a copy of the search for each printer's sink. The two theorems say that each is the `fun` it
  replaced: an equation between `IO` actions, true by unfolding the definition.

  Main theorems: `searchPathOn_eq`, `searchStdinOn_eq`.
  -/
  namespace Leangrep.Core.SearchWorker

  /-- `searchPathOn` is the search of a file that `search` used to write as a `fun`. -/
  theorem searchPathOn_eq (searcher : Searcher) (matcher : PatternMatcher) (path : String)
      {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
      (lineBuffer : Searcher.LineBuffer) :
      searchPathOn searcher matcher path sink cache lineBuffer =
        searcher.searchPath matcher cache path sink lineBuffer := rfl

  /-- info: 'Leangrep.Core.SearchWorker.searchPathOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms searchPathOn_eq

  /-- `searchStdinOn` is the search of stdin that `search` used to write as a `fun`. -/
  theorem searchStdinOn_eq (searcher : Searcher) (matcher : PatternMatcher)
      {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
      (lineBuffer : Searcher.LineBuffer) :
      searchStdinOn searcher matcher sink cache lineBuffer =
        searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer := rfl

  /-- info: 'Leangrep.Core.SearchWorker.searchStdinOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms searchStdinOn_eq

  end Leangrep.Core.SearchWorker
  ```
- Step 3, use them. In `SearchWorker.search`, replace these five lines
  ```lean
        self.searchWith path fun sink cache lineBuffer =>
          searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer
      else
        self.searchWith path fun sink cache lineBuffer =>
          searcher.searchPath matcher cache path sink lineBuffer
  ```
  by these three (the indentation of the lines they replace):
  ```lean
        self.searchWith path (searchStdinOn searcher matcher)
      else
        self.searchWith path (searchPathOn searcher matcher path)
  ```
  and put a new line holding exactly `@[inline]` directly above each of these two lines (below
  the doc comment of each):
  ```lean
  private def step {S : Type} (take : S → ByteArray × S) (write : ByteArray → IO Unit)
  def searchWith (self : SearchWorker) (path : String)
  ```
- The module header (a comment). In `Leangrep/Core/Search.lean`, add this bullet as the last of
  "Deliberate differences from the Rust:", directly above the header's closing `-/`:
  ```
  - One copy of the search for each printer's sink (P18.2b): `search` hands `searchWith` the
    definitions `searchPathOn` and `searchStdinOn`, not a `fun`, and `searchWith` and
    `DrainSink.step` are `@[inline]`. The compiler then specialises the searcher for the standard,
    the summary and the JSON sink, and a sink event is a direct call, not a call through the
    `Sink` instance's closure. `LeangrepProofs/Core/Search.lean` proves each definition equal to
    the `fun` it replaced.
  ```
- Check that the compiler did it (the time alone could come from elsewhere):
  `/usr/bin/grep -c 'Printer_SummarySink_matched___at_' .lake/build/ir/Leangrep/Core/Search.c`
  prints 0 before the task and a number above 0 after step 3 (63 in session 221):
  the generated C of `search` then holds its own copies of the summary sink's `matched`.
  If it still prints 0, the specialisation did not happen: check that both `@[specialize]` and
  the `@[inline]` on `searchWith` are there, and stop if they are.
- The four commands. Expected: `lake build` "Build completed successfully (440 jobs)" (one more
  job, the new module); `lake test` as in P18.2a (`search-worker: 1398 passed, 0 failed, 0
  skipped` is the suite that calls `searchWith`); `scripts/difftest.sh` and `scripts/lint.sh` as
  in P18.2a.
- The gate (`X` = `b`). Target cases: `ml_dense_1m`, `ml_dense_4m`, `one_count_matches_dense`,
  `one_only_matching_dense`, `one_dense_captures`, `json_invert_2m`, `json_invert_8m`,
  `one_count_dense`, `one_count_invert_dense`. Session 221 saw (base `fe12ef1984f5a1dd`, new
  `9736f98f67a6f4b8`):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_literal | 40 | 38 | -5.0% |
  | tree_literal_pipe | 39 | 37 | -5.1% |
  | tree_literal_casei | 48 | 47 | -2.1% |
  | one_literal | 10 | 10 | +0.0% |
  | one_literal_casei | 19 | 19 | +0.0% |
  | one_literal_word | 15 | 16 | +6.7% |
  | one_dense | 30 | 29 | -3.3% |
  | one_invert | 648 | 570 | -12.0% |
  | one_every_line | 539 | 486 | -9.8% |
  | one_only_matching | 48 | 41 | -14.6% |
  | one_multiline | 21 | 20 | -4.8% |
  | ml_dense_1m | 72 | 32 | -55.6% |
  | ml_dense_4m | 262 | 104 | -60.3% |
  | out_invert_2m | 58 | 53 | -8.6% |
  | out_invert_8m | 477 | 431 | -9.6% |
  | json_invert_2m | 197 | 165 | -16.2% |
  | json_invert_8m | 1859 | 1524 | -18.0% |
  | one_only_matching_count | 18 | 18 | +0.0% |
  | one_dense_captures | 151 | 118 | -21.9% |
  | one_count_dense | 89 | 77 | -13.5% |
  | one_count_matches_dense | 845 | 442 | -47.7% |
  | one_only_matching_dense | 1045 | 764 | -26.9% |
  | one_count_invert_dense | 171 | 143 | -16.4% |

  The binary grows by 433,848 bytes (six copies of the search: three sinks, a file or stdin);
  the short cases did not move (`one_literal` and `start_literal`: medians of 60 runs within
  0.1 ms of the base).
- Done when: `searchPathOn_eq` and `searchStdinOn_eq` are proved as printed, each with its
  guard; `search` calls `searchWith` with the two definitions; the `grep -c` above prints more
  than 0; the four commands pass; the gate holds; the header bullet is there; PROGRESS.md has
  both gate tables. PORT_MAP.md: add `P18.2b` to the task column of the `search.rs` row
  (`Leangrep/Core/Search.lean`) and to its notes "`search` passes `searchPathOn`/`searchStdinOn`,
  so the search is specialised for each sink (P18.2b)". PLAN.md "The library" (Phase 13): add the
  line `LeangrepProofs/Core/Search.lean                   P18.2b`.

### P18.2c `[x]` The standard printer's line path is inlined (attributes only)
- Depends on: P18.2b (a sink's functions can be inlined into the search only once the search
  knows its sink).
- Files: `Leangrep/Printer/Standard.lean`, `Leangrep/Printer/Counter.lean`,
  `Leangrep/Printer/Util.lean`, `Leangrep/Searcher/Sink.lean`. No file under `LeangrepProofs/`
  or `Tests/` changes; no theorem (rule 1 in this step).
- The change: 28 new lines, each holding exactly `@[inline]`, each directly above one of the
  lines below, as in P18.2a (each line occurs once in its file as printed; the new line stands
  below the definition's doc comment, if it has one).

  `Leangrep/Printer/Standard.lean` (25; the first thirteen are in `namespace StandardImpl`, the
  next eight in `namespace PreludeWriter`, then three in `StandardImpl` again, the last in
  `namespace StandardSink`):
  ```lean
  def fromMatch (searcher : Searcher) (sink : StandardSink M Cache) (mat : SinkMatch) :
  def config (self : StandardImpl M Cache) : StandardConfig := self.printerSink.standard.config
  def path (self : StandardImpl M Cache) : Option PrinterPath := self.printerSink.path
  def isContext (self : StandardImpl M Cache) : Bool := self.sunk.contextKind.isSome
  def separatorField (self : StandardImpl M Cache) : ByteArray :=
  def exceedsMaxColumns (self : StandardImpl M Cache) (len : Nat) : Bool :=
  def hasLineTerminator (self : StandardImpl M Cache) (buf : ByteArray) : Bool :=
  def write (buf : ByteArray) : W Unit := modify (·.write buf)
  def writeLineTerm (self : StandardImpl M Cache) : W Unit := write self.searcher.lineTerminator.asBytes
  def writeSpec (spec : ColorSpec) (buf : ByteArray) : W Unit :=
  def writePath (self : StandardImpl M Cache) (path : PrinterPath) : W Unit :=
  def writeLine (self : StandardImpl M Cache) (line : ByteArray) : W Unit := do
  def writeSearchPrelude (self : StandardImpl M Cache) : W Unit := do
  def new (std : StandardImpl M Cache) : PreludeWriter M Cache := { std, fieldSeparator := std.separatorField }
  def config (self : PreludeWriter M Cache) : StandardConfig := self.std.config
  def writeSeparator (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := do
  def «end» (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := self.writeSeparator
  def writePath (self : PreludeWriter M Cache) : W (PreludeWriter M Cache) := do
  def writeLineNumber (self : PreludeWriter M Cache) (line : Option Nat) : W (PreludeWriter M Cache) := do
  def writeColumnNumber (self : PreludeWriter M Cache) (column : Option Nat) : W (PreludeWriter M Cache) := do
  def writeByteOffset (self : PreludeWriter M Cache) (offset : Nat) : W (PreludeWriter M Cache) := do
  def writePrelude (self : StandardImpl M Cache) (absoluteByteOffset : Nat) (lineNumber : Option Nat)
  def sinkFast (self : StandardImpl M Cache) : W Unit := do
  def sink (self : StandardImpl M Cache) : W Unit := do
  def withWriter (self : StandardSink M Cache) (f : StandardSink M Cache → W Unit) :
  ```
  `Leangrep/Printer/Counter.lean` (1), `Leangrep/Printer/Util.lean` (1, in `namespace Sunk`),
  `Leangrep/Searcher/Sink.lean` (1):
  ```lean
  def write (self : CounterWriter) (buf : ByteArray) : CounterWriter :=
  def fromSinkMatch (sunk : SinkMatch) (originalMatches : Array Match)
  def SinkMatch.bytes (self : SinkMatch) : ByteArray :=
  ```
- The module header (a comment). In `Leangrep/Printer/Standard.lean`, add this bullet as the
  last of "Deliberate differences from Rust:", directly above the header's closing `-/`:
  ```
  - `@[inline]` (P18.2c) on the functions that print a plain line: `StandardImpl`'s getters,
    `write`, `writeLineTerm`, `writeSpec`, `writePath`, `writeLine`, `writeSearchPrelude`, every
    `PreludeWriter` function, `writePrelude`, `sinkFast`, `sink`, `fromMatch`, and
    `StandardSink.withWriter` (with `CounterWriter.write`, `Sunk.fromSinkMatch` and
    `SinkMatch.bytes` in their modules). A function in `W` that is called, not inlined, returns
    the writer in a pair in an `Except`: two objects for each call, about fifteen calls for each
    line. No definition changes.
  ```
- Check the edit: `/usr/bin/grep -c -x '@\[inline\]' FILE` prints 25 for
  `Leangrep/Printer/Standard.lean`, 1 for `Leangrep/Printer/Counter.lean`, 1 for
  `Leangrep/Printer/Util.lean` and 1 for `Leangrep/Searcher/Sink.lean` (each prints 0 before).
- The four commands, with the numbers of P18.2b.
- The gate (`X` = `c`). Target cases: `one_invert`, `out_invert_2m`, `out_invert_8m`. Session 221
  saw (base `9736f98f67a6f4b8`, new `0bc5bc16e0b72ff6`):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_literal | 38 | 39 | +2.6% |
  | tree_literal_pipe | 37 | 37 | +0.0% |
  | tree_literal_casei | 47 | 47 | +0.0% |
  | one_literal | 10 | 10 | +0.0% |
  | one_literal_casei | 19 | 19 | +0.0% |
  | one_literal_word | 16 | 16 | +0.0% |
  | one_dense | 29 | 28 | -3.4% |
  | one_invert | 570 | 453 | -20.5% |
  | one_every_line | 486 | 488 | +0.4% |
  | one_only_matching | 41 | 41 | +0.0% |
  | one_multiline | 20 | 21 | +5.0% |
  | ml_dense_1m | 32 | 32 | +0.0% |
  | ml_dense_4m | 104 | 106 | +1.9% |
  | out_invert_2m | 53 | 42 | -20.8% |
  | out_invert_8m | 431 | 319 | -26.0% |
  | json_invert_2m | 165 | 164 | -0.6% |
  | json_invert_8m | 1524 | 1526 | +0.1% |
  | one_only_matching_count | 18 | 18 | +0.0% |
  | one_dense_captures | 118 | 114 | -3.4% |
  | one_count_dense | 77 | 79 | +2.6% |
  | one_count_matches_dense | 442 | 444 | +0.5% |
  | one_only_matching_dense | 764 | 769 | +0.7% |
  | one_count_invert_dense | 143 | 142 | -0.7% |

- Done when: the four counts are 25, 1, 1 and 1; the four commands pass; the gate holds; the
  header bullet is there; PROGRESS.md has both gate tables. PORT_MAP.md: add `P18.2c` to the task
  column of the `standard.rs` row.

### P18.2d `[x]` `trimLineTerminator` reads the terminator in place: `isSuffixRange`, proved equal (the rewrite)
- Depends on: P18.2c.
- Files: `Leangrep/Printer/Util.lean`, `Tests/PrinterUtil.lean`, new
  `LeangrepProofs/Printer/Util.lean`, `LeangrepProofs.lean` (one import).
- `trimLineTerminator` (`Leangrep/Printer/Util.lean`) tests
  `lineterm.isSuffix (buf.extract line.start line.end)`: a copy of the range to compare its last
  byte (finding 3). Its callers with a long range are `findIterAtInContext` and
  `Replacer.replaceAll`, which pass `Match.new 0 range.end`; `writeColoredMatches` and the two
  multi-line sinks pass one line. The task adds `isSuffixRange`, which reads that byte in the
  buffer, proves it equal to the old test, and makes `trimLineTerminator` call it.
  `LineTerminator.isSuffix` (`Leangrep/Matcher.lean`) does not change.
- Step 1, the definition. In `Leangrep/Printer/Util.lean`, directly above the doc comment that
  starts ``/-- If `buf[line]` ends with the searcher's line terminator, the range without it``
  (the comment of `trimLineTerminator`), insert (it compiled as printed):
  ```lean
  /-- `lineTerm.isSuffix (buf.extract start «end»)` without the copy: does `buf[start..end]`, its end
  clamped to the buffer as `extract` clamps it, end with the terminator's last byte? Equal to that
  expression (`LeangrepProofs/Printer/Util.lean`, `isSuffixRange_eq`). `findIterAtInContext` and
  `Replacer.replaceAll` ask it of `buf[0..end]`, the whole buffer up to the line's end, for every
  line whose matches are looked at: that copy cost 9 to 18% of such searches (PLAN.md P18.2d). -/
  def isSuffixRange (lineTerm : LineTerminator) (buf : ByteArray) (start «end» : Nat) : Bool :=
    let stop := min «end» buf.size
    start < stop && buf[stop - 1]! == lineTerm.asByte
  ```
  `trimLineTerminator` is untouched in this step, so the binary does what it did.
- Step 2, run first (rule 3). Paste this block into `Tests/PrinterUtil.lean` directly above the
  line `def run : TestM Unit := do`, and add the line `  isSuffixRangeChecks` as the last line of
  `run` (after the `checkEq "sunk empty" ...` line, two spaces of indentation). It compares
  `isSuffixRange` with `isSuffix` of the copy for every start and end from 0 to two past the
  buffer, and `trimLineTerminator` with its body before this task written out. It typechecks and
  passes as printed, before step 4 and after it: `lake test -- printer-util` prints
  `  [isSuffixRange] 1248 comparisons (150 with the terminator, 348 with the end past the buffer)`
  and `printer-util: 101 passed, 0 failed, 0 skipped` (97 before: four checks).
  ```lean
  /-- PLAN.md P18.2d (run first): `isSuffixRange`, which reads one byte of the buffer, gives the answer
  of `LineTerminator.isSuffix` on the copied bytes, and `trimLineTerminator` the result of its body
  before P18.2d (the test written with the copy): for the terminators `\n`, CRLF and NUL, on buffers
  with and without a terminator, for every start and end from 0 to two past the buffer's size (an
  end past the buffer is clamped by `extract`; a start past the end gives no bytes). -/
  def isSuffixRangeChecks : TestM Unit := do
    let old (searcher : Searcher) (buf : ByteArray) (line : Match) : ByteArray × Match :=
      let lineterm := searcher.lineTerminator
      if lineterm.isSuffix (buf.extract line.start line.end) then
        let e := line.end - 1
        let e := if lineterm.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8 then e - 1 else e
        (buf.extract e line.end, line.withEnd e)
      else (.empty, line)
    let nulLine : Searcher := ({ lineTerm := .byte 0 } : Searcher.Config).build
    let mut comps := 0
    let mut yes := 0
    let mut clamped := 0
    let mut diffs := 0
    for buf in [b "", b "\n", b "a", b "foo\n", b "foo\r\n", b "foo\nbar", b "a\n\nb\n", b "x\x00y\x00",
        b "\r\n\r\n"] do
      for searcher in [singleLine, crlfLine, nulLine] do
        let t := searcher.lineTerminator
        for start in [0:buf.size + 3] do
          for stop in [0:buf.size + 3] do
            let fast := isSuffixRange t buf start stop
            comps := comps + 1
            if fast then yes := yes + 1
            if stop > buf.size then clamped := clamped + 1
            if fast != t.isSuffix (buf.extract start stop) then
              diffs := diffs + 1
              fail "printer-util/isSuffixRange" s!"{repr buf.toList} {repr t} start {start} stop {stop}"
            -- `trimLineTerminator` is asked about lines only: a range (`Match.new` panics on
            -- `start > end`) that does not start between a `\r` and its `\n` (`withEnd` panics).
            if start ≤ stop && !(t.isCrlf && start + 1 == stop) then
              let line := Match.new start stop
              let (t1, m1) := trimLineTerminator searcher buf line
              let (t2, m2) := old searcher buf line
              if t1 != t2 || m1 != m2 then
                diffs := diffs + 1
                fail "printer-util/trimLineTerminator" s!"{repr buf.toList} {repr t} {start} {stop}"
    IO.println s!"  [isSuffixRange] {comps} comparisons ({yes} with the terminator, {clamped} with the end past the buffer)"
    checkEq "printer-util/isSuffixRange/differences" diffs 0
    check s!"printer-util/isSuffixRange/covers comparisons: {comps}, at least 800" (comps ≥ 800)
    check s!"printer-util/isSuffixRange/covers a terminator: {yes}, at least 100" (yes ≥ 100)
    check s!"printer-util/isSuffixRange/covers a clamped end: {clamped}, at least 300" (clamped ≥ 300)
  ```
  (The comparison of `trimLineTerminator` leaves out a one-byte range in CRLF mode: on `\n`
  after `\r` the function, before and after this task, calls `Match.withEnd` with an end before
  the start, which panics. No caller passes such a range: a line never starts between `\r` and
  `\n`.)
- Step 3, the first theorem. New file `LeangrepProofs/Printer/Util.lean`, whole as printed here
  (it compiled as printed on the tree before step 4); in `LeangrepProofs.lean` add the line
  `import LeangrepProofs.Printer.Util` directly below `import LeangrepProofs.Memchr`. `lake build`
  passes (441 jobs: one more):
  ```lean
  import Leangrep.Printer.Util
  import LeangrepProofs.Basic

  /-!
  # Proofs about `Leangrep/Printer/Util.lean` (PLAN.md P18.2d)

  `trimLineTerminator` asks whether `buf[line]` ends with the searcher's line terminator. It used
  to ask `LineTerminator.isSuffix` of a copy of those bytes; it now asks `isSuffixRange`, which reads
  the one byte in place. `isSuffixRange_eq` says the two tests are the same, and
  `trimLineTerminator_eq` that the function is the one it was, written out with the old test.

  Main theorems: `isSuffixRange_eq`, `trimLineTerminator_eq`.
  -/
  namespace Leangrep.Printer

  open Leangrep.Matcher (Match LineTerminator)

  /-- Reading the last byte of `buf[start..stop]` in place is `isSuffix` of the copy: `extract`
  clamps the end to the buffer, and its last byte is the buffer's byte before that end. -/
  theorem isSuffixRange_eq (lineTerm : LineTerminator) (buf : ByteArray) (start stop : Nat) :
      isSuffixRange lineTerm buf start stop = lineTerm.isSuffix (buf.extract start stop) := by
    unfold isSuffixRange LineTerminator.isSuffix
    have hsz : (buf.extract start stop).size = min stop buf.size - start := ByteArray.size_extract
    by_cases h : start < min stop buf.size
    · have hpos : (buf.extract start stop).size > 0 := by omega
      have hidx : (buf.extract start stop).size - 1 < (buf.extract start stop).size := by omega
      have hb : min stop buf.size - 1 < buf.size := by omega
      have hlast : (buf.extract start stop)[(buf.extract start stop).size - 1]! =
          buf[min stop buf.size - 1]! := by
        rw [getElem!_pos (buf.extract start stop) _ hidx, getElem!_pos buf _ hb,
          ByteArray.getElem_extract hidx]
        congr 1
        omega
      simp only [h, hpos, hlast]
    · have h0 : ¬ (buf.extract start stop).size > 0 := by omega
      simp only [h, h0, decide_false, Bool.false_and]

  /-- info: 'Leangrep.Printer.isSuffixRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms isSuffixRange_eq

  end Leangrep.Printer
  ```
- Step 4, the call. In `trimLineTerminator`, replace the line
  ```lean
    if lineterm.isSuffix (buf.extract line.start line.end) then
  ```
  by
  ```lean
    if isSuffixRange lineterm buf line.start line.end then
  ```
  Nothing else in the function changes (`buf.extract e line.end` in its result stays: it is the
  removed terminator, one or two bytes). `lake test -- printer-util` prints the same line and
  101 passed.
- Step 5, the second theorem, which says the function is the one it was. It needs step 4 (before
  it both sides are the same text and `simp only` has nothing to do). In
  `LeangrepProofs/Printer/Util.lean`, insert directly above the last line, `end Leangrep.Printer`
  (the file then compiled as a whole in session 221):
  ```lean
  /-- `trimLineTerminator` is the function it was before P18.2d: its body with the test written as
  `isSuffix` of the copied bytes. -/
  theorem trimLineTerminator_eq (searcher : Searcher) (buf : ByteArray) (line : Match) :
      trimLineTerminator searcher buf line =
        (if searcher.lineTerminator.isSuffix (buf.extract line.start line.end) then
          let e := line.end - 1
          let e := if searcher.lineTerminator.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8
            then e - 1 else e
          (buf.extract e line.end, line.withEnd e)
        else (.empty, line)) := by
    unfold trimLineTerminator
    simp only [isSuffixRange_eq]

  /-- info: 'Leangrep.Printer.trimLineTerminator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms trimLineTerminator_eq
  ```
- The module header (a comment). In `Leangrep/Printer/Util.lean`, add this bullet as the last
  of "Deliberate differences from Rust:", directly above the header's closing `-/`:
  ```
  - `trimLineTerminator` tests the terminator with `isSuffixRange` (P18.2d), which reads the last
    byte of the range in the buffer; Rust's `lineterm.is_suffix(&buf[*line])` reads it through a
    slice, and the port's first form copied the range to do so. `LeangrepProofs/Printer/Util.lean`
    proves the two tests equal (`isSuffixRange_eq`).
  ```
- The four commands. Expected: `lake build` "Build completed successfully (441 jobs)" (one more
  job); `lake test` 74 summary lines that sum to 732,437 passed, 0 failed, 25,968 skipped (four
  more: `printer-util` 101); `scripts/difftest.sh` and `scripts/lint.sh` as before.
- The gate (`X` = `d`). Target cases: `json_invert_2m`, `json_invert_8m`,
  `one_count_matches_dense`, `one_only_matching_dense`, `one_dense_captures`. Session 221 saw
  (base `0bc5bc16e0b72ff6`, new `73354a300d935678`):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_literal | 39 | 38 | -2.6% |
  | tree_literal_pipe | 37 | 37 | +0.0% |
  | tree_literal_casei | 47 | 47 | +0.0% |
  | one_literal | 10 | 10 | +0.0% |
  | one_literal_casei | 19 | 19 | +0.0% |
  | one_literal_word | 16 | 16 | +0.0% |
  | one_dense | 28 | 28 | +0.0% |
  | one_invert | 453 | 444 | -2.0% |
  | one_every_line | 488 | 495 | +1.4% |
  | one_only_matching | 41 | 39 | -4.9% |
  | one_multiline | 21 | 20 | -4.8% |
  | ml_dense_1m | 32 | 32 | +0.0% |
  | ml_dense_4m | 106 | 103 | -2.8% |
  | out_invert_2m | 42 | 42 | +0.0% |
  | out_invert_8m | 319 | 315 | -1.3% |
  | json_invert_2m | 164 | 137 | -16.5% |
  | json_invert_8m | 1526 | 1266 | -17.0% |
  | one_only_matching_count | 18 | 18 | +0.0% |
  | one_dense_captures | 114 | 105 | -7.9% |
  | one_count_dense | 79 | 80 | +1.3% |
  | one_count_matches_dense | 444 | 357 | -19.6% |
  | one_only_matching_dense | 769 | 693 | -9.9% |
  | one_count_invert_dense | 142 | 143 | +0.7% |

- Done when: `isSuffixRange_eq` and `trimLineTerminator_eq` are proved as printed, each with its
  guard (`LeangrepProofs/Printer/Util.lean` is step 3's file with step 5's block in it);
  `trimLineTerminator` calls `isSuffixRange`; `lake test -- printer-util` prints the
  `[isSuffixRange]` line and 101 passed; the four commands pass; the gate holds; the header bullet
  is there; PROGRESS.md has both gate tables, and its "Sub-slice copies" note says that
  `trimLineTerminator` no longer copies and that `findIterAtInContext`'s haystack copy remains.
  PORT_MAP.md: add `P18.2d` to the task column of the printer's `util.rs` row and to its notes
  "`trimLineTerminator` reads the terminator in place (`isSuffixRange`, proved equal: P18.2d)".
  PLAN.md "The library" (Phase 13): add the line
  `LeangrepProofs/Printer/Util.lean                  P18.2d`.

### P18.2e `[x]` The step's table, and the merge (rules 5 and 6)
- Depends on: P18.2a to P18.2d, each `[x]` or dropped by rule 4 (in the worktree's PLAN.md).
- Step 1. Run the rule 6 paired timing protocol in the active step worktree using
  `.lake/p18.2/base` and the final candidate. Save both tables and all raw logs.
- Step 2. Merge if at least one target (the targets of retained P18.2 tasks) passes rule 4
  and all cases pass rule 3. If all port tasks were dropped, record “not merged.”

- Step 3, the records, in the worktree, committed to `p18.2`: mark this task `[x]`; a
  PROGRESS.md entry with the whole table, its two lines of geometric means, each run's `uptime`,
  both sha256 and the decision with its reason; in "Performance notes", one line under "Phase 18,
  the starting point" with the two geometric means after the step; and, from "What the step
  leaves out" above, its first two items added to the note "Output held per file (P1.6)" (the
  stdout block buffer, `DrainSink`'s drain after every event) and its last item to the note "Line
  copies, and one buffer copy per search" (what a printed line still allocates). Those notes
  have their `-- ponytail:` markers: no new one. Show the user the whole table in the session's
  last message.
- Step 4a, if the decision is to merge: in the main checkout (the only commands of the step that
  run there, with step 4b's), `git merge --no-ff p18.2`. A
  conflict in PLAN.md, PROGRESS.md or DECISIONS.md (a session on `main` planned another step
  meanwhile) is resolved by keeping both sides, PROGRESS.md's entries in merge order with the
  later ones renumbered. Then, in the main checkout, the four commands (the numbers of P18.2d)
  and `sha256sum .lake/build/bin/leangrep` (the sha256 of the worktree's binary). Do not push.
  The worktree and the branch stay.
- Step 4b, if not: nothing is merged and the branch `p18.2` is kept. In the main checkout,
  mark P18.2a to P18.2e `[x]` with the words "not merged" added to each title, add a
  PROGRESS.md entry with the table and the reason (copied from the branch's entry), and commit
  those two files to `main`.
- Done when: PROGRESS.md on `main` has the 54-row table with both lines of geometric means and
  the decision; on a merge, `git log --oneline -1 main` is the merge commit, the four commands
  pass in the main checkout and `git status --porcelain` there is empty; the user has seen the
  table.

### P18.3 The search entry, variant A (a step of three tasks: P18.3a to P18.3c; P18.3b waits for the user)

Planned in session 222 from session 220's brief (PR-20 candidate 1; DECISIONS.md A-31 has the
request and the readings). The measurements came first: a detached worktree at `72f1791` with
P18.1's two insertions in `scripts/bench.sh` and P18.2's four port tasks applied (the tree after
P18.2d, binary `73354a300d935678`, as PLAN.md P18.2d prints it), each variant built by
`lake build leangrep` and timed by `scripts/bench.sh -n 5 -t 300`, every row `ok`. PROGRESS.md
session 222 has the runs. The files are kept in
`/home/semar/.cache/leangrep-baselines/phase18-p18.3/` (`plan/` the text below as files and
patches, `runs/` the outputs, `bin/` the binaries): evidence, not a dependency. The tasks need only
this file.

**The step is built after P18.2e**, on the `main` that P18.2e leaves (A-31; Phase 18's "may run
side by side" is not used: P18.3b changes `Leangrep/Searcher/Core.lean`, a file of P18.2a, and
every number below was measured on the tree with P18.2). If P18.2e ended "not merged", the tasks'
text still applies (P18.2 changes no line the tasks name: `git apply --check` of the step's patch
passed on `72f1791`), the job counts and test totals are 2 jobs and 4 passes lower, and the
tables' times are not predictions: the gate decides as written.

**What the measurements found.**

1. **Where one matching line's time goes after P18.2.** `one_every_line` (`-c ''`: 797,435 lines,
   one engine entry for each), 1,487 samples in 3 runs on the base: `findByLineFast` 71.9%
   inclusive, of which `RegexMatcher.candidateLine` 48.5%, `Meta.Core.searchHalf` 43.7%,
   `Hybrid.DFA.trySearchFwd` 34.7%, `findFwdImp` 30.8%, `fwdLoop` 21.0%; the rest of the round
   (counting the line, the sink) 20.5%. The allocator is about half of the flat time
   (`lean_alloc_small_object_core` 15.5%, `mi_free` 14.8%, `lean_dec_ref_cold` 9.3%). A matching
   line makes 40 small allocations (gdb, a breakpoint on `lean_alloc_small_object_core`, 919 lines,
   the run with no match and the start-up of the lazy DFA subtracted): 14 in the lazy DFA's
   search, 5 in `meta` and grep-regex above it, 10 in `findByLineFast`, 11 in the round's
   remainder.
2. **Two of the brief's four target cases never enter the lazy DFA.** `-c e` and
   `--count-matches e` are one literal, so `meta` answers them with `Pre` (a `memchr` search).
   Their entry is the searcher's loop and the wrappers above the strategy: 18 of the 29
   allocations of a line that matches `-c e`.
3. **A helper that is called, not inlined, costs a call and its result's wrappers.** A function
   in `LazyM` (`ExceptT MatchError (StateM Cache)`) returns its result in an `Except` in a pair
   with the cache; one entry called `initFwd`, `Cache.searchStart`, `searchUpdate`, `step`,
   `DFA.nextState` and `searchFinish` that way. And the one-line accessors of the entry
   (`LazyStateID.isTagged` and its seven siblings, `Input.start`, `Input.end`, `ByteClasses.get`)
   are C functions in other modules' files, called for each test (read in the generated C of
   `fwdLoop` and `fwdAfter`). P13.32 found the same for the two lookups of the scan loop.
4. **A `for` loop in `CoreM` is compiled with a closure for its body and tuples for each round's
   result**, as P17.5 found for the `while` loops of the lazy DFA. `matchByLineFast`'s loop makes
   one round for each matching line.
5. **What did not move a case** (each built and timed; PROGRESS.md session 222 has the rows):
   `@[inline]` on `meta`'s wrappers (`withHybrid`, `onForward`, `Strategy.searchHalf`,
   `searchHalfWith`: the allocations of a line went up, 40.5 to 43.6, because a `{ c with .. }`
   that is inlined is no longer updated in place); `@[inline]` on the accessors above the lazy DFA
   (`Input.new`, `setSpan`, `RegexMatcher.window`, `Matcher.Match.new`); `findByLineFast`'s own
   loop as a recursion (3 allocations fewer, the same times: a call of it makes one round); the
   loop of `LineStep.matches` as a recursion (the invert path: under 5%); and a match cell reused
   in `fwdAfter` (the compiler merges the two branches back into one allocation).

**What the step does.** P18.3a adds 37 `@[inline]` lines in the lazy DFA and the accessors it
reads. P18.3b writes `matchByLineFast`'s loop as a recursion, `matchByLineFastGo`, proves it equal
and makes `matchByLine` call it. P18.3c is the step's table, the merge, and rule 7. Best of five,
ms, session 222 (five passes of each binary, the best one: two in each order and the run with
GNU grep; `uptime` load 1.0 to 3.9: a video call ran beside them, so a case under 20 ms reads 1
ms more or less from pass to pass). The 16 cases of 54 where a column moves by 4% or more
(PROGRESS.md session 222 has all 54):

| case | rg | base | after a | after b | a | b | the step | after b ÷ rg |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| tree_files | 8 | 17 | 16 | 17 | -5.9% | +6.2% | +0.0% | 2.1x |
| tree_re_literal_suffix | 13 | 44 | 42 | 43 | -4.5% | +2.4% | -2.3% | 3.3x |
| one_literal_casei | 7 | 20 | 19 | 19 | -5.0% | +0.0% | -5.0% | 2.7x |
| one_literal_word | 6 | 16 | 15 | 16 | -6.2% | +6.7% | +0.0% | 2.7x |
| one_dense | 8 | 29 | 28 | 27 | -3.4% | -3.6% | -6.9% | 3.4x |
| one_every_line | 30 | 494 | 411 | 383 | -16.8% | -6.8% | -22.5% | 12.8x |
| one_only_matching | 11 | 40 | 38 | 38 | -5.0% | +0.0% | -5.0% | 3.5x |
| one_multiline | 11 | 21 | 20 | 21 | -4.8% | +5.0% | +0.0% | 1.9x |
| one_dense_captures | 10 | 104 | 99 | 99 | -4.8% | +0.0% | -4.8% | 9.9x |
| one_needles_dense | 10 | 53 | 50 | 49 | -5.7% | -2.0% | -7.5% | 4.9x |
| compile_words_100 | 5 | 8 | 7 | 8 | -12.5% | +14.3% | +0.0% | 1.6x |
| one_count_dense | 11 | 78 | 75 | 69 | -3.8% | -8.0% | -11.5% | 6.3x |
| one_count_matches_dense | 28 | 359 | 353 | 336 | -1.7% | -4.8% | -6.4% | 12.0x |
| one_only_matching_dense | 61 | 697 | 600 | 585 | -13.9% | -2.5% | -16.1% | 9.6x |
| one_count_invert_dense | 17 | 142 | 138 | 144 | -2.8% | +4.3% | +1.4% | 8.5x |
| one_words_100 | 31 | 149 | 153 | 155 | +2.7% | +1.3% | +4.0% | 5.0x |

The columns a and b are each task against the binary before it; "the step" is the base (`main`
with P18.2) against the last. Small allocations for one line that matches `-c ''` and one that
matches `-c e` (counted as in finding 1): 40.3 and 28.9 on the base, 36.3 and 28.9 after P18.3a,
32.3 and 24.9 after P18.3b. All 54 cases with GNU grep, the base against the binary after
P18.3b, means of five (the table of rule 6; PROGRESS.md session 222 has it): after ÷ before
0.968 on the geometric mean (0.971 over the first 47 cases), after ÷ rg 3.39x (3.09x over the
first 47), no case more than 8% slower.

**P18.3b is at rule 4's bar and waits for the user** (DECISIONS.md Q-33). Its two target cases
are 6.8% and 8.0% faster than after P18.3a (`one_every_line` 411 to 383 ms, `one_count_dense` 75
to 69: the best of five passes of five runs), `one_count_matches_dense` 4.8%, and no case is
slower by rule 3 (the cells above +4% in column b are one millisecond of a case under 20 ms,
and `one_count_invert_dense`, 138 to 144, which a single batch had at 141 to 138). The historical minima do not decide the revised gate. P18.3b waits for Q-33.
If approved, run its paired gate on a quiet machine at the original strict 8% threshold.

**Rule 1 in this step.** P18.3a adds attributes and changes no definition: by A-30's reading it
ships no theorem, and its guard is the proof library that still compiles (`scanFwdFast_eq` and the
four theorems of `Meta/Strategy.lean` are about definitions whose callees it marks) and the four
commands. DECISIONS.md Q-30 asks the user whether that reading holds; nothing waits for the
answer. P18.3b replaces a call: `matchByLineFast` stays in the port as it is, the specification
(as `scanFwd` stayed in P13.32), `private` removed so that a theorem can name it, and
`matchByLineFastGo_eq` says that the recursion `matchByLine` now calls is that function, for any
lawful monad under the searcher's, any matcher and any sink. `IO`, the monad the binary runs the
search in, has no `LawfulMonad` instance in this toolchain's core: the proof module proves one and
states the theorem for `IO` too (`matchByLineFastGo_eq_io`).

**The brief's prerequisite is not built.** Session 220's brief said `fwdLoop` and `fwdAfter`, which
are `partial`, must be made total first. Nothing in this step rewrites inside them or states a
theorem about them (an attribute on a function they call needs neither), so they stay as they
are. A rewrite of the loop itself is in "What the step leaves out".

**Session 222 estimate for rule 7.** After P18.3a `one_every_line` is 411 ms
against rg's 30, 13.7 times; after P18.3b 383 ms, 12.8 times (the whole step:
22% faster). Not 5 either way. P18.3c decides from the measured retained binary.
What this session's profile says of variant B is in P18.3c.

**What the step leaves out, with the measurement** (DECISIONS.md PR-22 has these as a proposal;
nothing here waits for it).
- *The search progress of the lazy DFA.* `Cache.progress` is an `Option SearchProgress`: every
  search allocates the two cells in `searchStart` and frees them in `searchFinish` (2 of the 10
  allocations the lazy DFA's entry still makes after P18.3a). Two numbers and a flag in `Cache`
  could remove those cells. Prove preservation through a decoding function (PR-22 and PR-24).
- *The `Scan` record and the match in the loop.* `scanFwdFast` returns its four values in a
  record (1 allocation for each scan), and `fwdAfter` makes a new `some (HalfMatch ..)` for each
  byte read in a match state (12 allocations for a match of `[A-Z]\w+`). Removing them means a
  loop with other parameters, proved equal to `fwdLoop`: `fwdLoop` and `fwdAfter` made total
  first (their measure needs `at < input.end` in `fwdAfter` and a bound on `scanFwdFast`'s
  position, so it is not "the same body with `termination_by`"), then an induction over a
  mutual recursion in `LazyM`. Not prototyped as a whole; the one piece that was (the match cell
  reused in place) moved nothing.
- *`Lines.locate`'s two `Option`s.* The C `memchr` and `memrchr` return `Option Nat`, an
  allocation for each line located (2 of a line's 40). A result without one changes
  `c/leangrep_memchr.c`: rule 9.
- *The reverse search's helpers.* `findRev`, `trySearchRev`, `revFinish` and
  `Start.Config.fromInputReverse` carry no attribute where their forward siblings do: the set
  was chosen from the forward search's profile, and no build with them was made or timed. The
  case to measure them on is `one_only_matching_dense`, whose every match runs the reverse search
  (`trySearchRev` 13.2% of 1,932 samples with the forward helpers inlined).
- *The haystack copy of `findIterAtInContext`* is 15.8% of `one_only_matching_dense` after
  P18.3a (`lean_byte_array_copy_slice`, 1,932 samples): PR-21 candidate 3, unchanged.

**The step's worktree and where its records go** (rule 5). Do this once, in the session that
takes P18.3a, with `main` clean and P18.2e `[x]`. Every line is run from the main checkout (the
repository root) and names the worktree by its path; none depends on a `cd` before it (the block
ran as printed in session 222, with a scratch path and `--detach` in place of `-b p18.3`):
```
git worktree add -b p18.3 ../leangrep-p18.3 main
ln -s "$PWD/reference" ../leangrep-p18.3/reference
cp -a .lake ../leangrep-p18.3/.lake
mkdir -p ../leangrep-p18.3/.lake/p18.3
(cd ../leangrep-p18.3 && lake build && sha256sum .lake/build/bin/leangrep)
(cd ../leangrep-p18.3 && cp .lake/build/bin/leangrep .lake/p18.3/base && git status --porcelain)
```
`lake build` there rebuilds nothing, the sha256 is the one of `main`'s binary (PROGRESS.md, the
session of P18.2e; `73354a300d935678...` if P18.2 was merged as planned and no port change came
between), and `git status` prints nothing (`reference` and `.lake` are ignored). `.lake/p18.3/` is
not tracked and is not a session scratchpad: it keeps the base binary and the gate outputs from
one session of the step to the next.
- **Every command of P18.3a and P18.3b runs in the worktree: write it as
  `cd ../leangrep-p18.3 && COMMAND`, in one call.** A shell that starts each call in the main
  checkout (an agent's does) runs a bare `lake test` on `main`, where it passes on the unchanged
  tree and proves nothing. The paths the tasks print (`.lake/p18.3/...`, `Leangrep/...`,
  `scripts/bench.sh`) are relative to the worktree. Edit the files of `../leangrep-p18.3/`, never
  those of the main checkout: before each of the four commands,
  `cd ../leangrep-p18.3 && git status --porcelain` lists the task's files, and
  `git status --porcelain` in the main checkout lists none.
- **Every commit of those tasks goes to the worktree's branch `p18.3`**: the port change, the
  `[x]` in PLAN.md, the PROGRESS.md entry (numbered as the next session in the worktree),
  PORT_MAP.md. Nothing of them goes to `main` before P18.3c. Do not push.
- **A session that looks for the step's next task reads PLAN.md in the worktree**
  (`git worktree list` shows `../leangrep-p18.3` once it exists): on `main` the markers of P18.3a
  and P18.3b stay `[ ]` until P18.3c.
- The tasks run in file order, each on the binary of the one before; P18.3b only with the
  user's answer to Q-33 (above).

**Task gate (rules 3 and 4).** Before editing, save the built binary as
`.lake/p18.3/before-X` (X is the task letter). After the four checks, use that binary
and the candidate in the phase's paired timing protocol. Use the targets named in the task and
the safe rollback procedure above if the gate fails.

- **What session 222 ran.** Each task's table below has the cases that moved by 4% or more, the
  best of five passes; the other cases are within 4% in both tasks (PROGRESS.md has all 54).
  The four commands ran on the tree after P18.3b; the job count and the totals printed for
  P18.3a are derived from that run (P18.3b adds one proof module, one job, and six checks).
- Record in PROGRESS.md: the paired timing tables, load readings and both binary hashes.

### P18.3a `[x]` The lazy DFA's entry is inlined: its helpers and the accessors it reads (attributes only)
- Depends on: P18.2e (`[x]`, merged or not). First do "The step's worktree" above.
- Files: `Leangrep/RegexAutomata/Hybrid/Dfa.lean`, `Hybrid/Id.lean`, `Hybrid/Search.lean`,
  `Leangrep/RegexAutomata/Util/Alphabet.lean`, `Util/Search.lean`, `Util/Start.lean`,
  `Leangrep/RegexSyntax/Hir.lean`. No file under `LeangrepProofs/` or `Tests/` changes; no theorem
  (rule 1 in this step).
- The change: 37 new lines, each holding exactly `@[inline]`, each directly above one of the
  lines below. Every line below starts in column 0 and occurs once in its file as printed
  (`/usr/bin/grep -c -x -F -- 'LINE' FILE` prints 1 for each: run it before editing). Where the
  definition has a doc comment, the new line stands between the comment and the definition. Do
  not change the lines themselves, and add no attribute to a definition that is not listed
  (finding 5: on `meta`'s wrappers it costs allocations; the reverse search's siblings were not
  measured: "What the step leaves out").

  `Leangrep/RegexAutomata/Hybrid/Dfa.lean` (12):
  ```lean
  def patternLen (self : DFA) : Nat := self.nfa.patternLen
  def len (self : SearchProgress) : Nat :=
  def searchStart (pos : Nat) : StateM Cache Unit :=
  def searchUpdate (pos : Nat) : StateM Cache Unit :=
  def searchFinish (pos : Nat) : StateM Cache Unit :=
  def getCachedStartId (self : DFA) (cache : Cache) (anchored : Anchored) (start : Start) :
  def nextState (self : DFA) (current : LazyStateID) (input : UInt8) :
  def nextEoiState (self : DFA) (current : LazyStateID) : LazyM CacheError LazyStateID := do
  def startState (self : DFA) (config : Util.Start.Config) : LazyM StartError LazyStateID := do
  def startStateForward (self : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  def startStateReverse (self : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  def matchPattern (self : DFA) (cache : Cache) (id : LazyStateID) (matchIndex : Nat) : PatternID :=
  ```
  `Leangrep/RegexAutomata/Hybrid/Id.lean` (8, all in `namespace LazyStateID`):
  ```lean
  def asUsizeUnchecked (self : LazyStateID) : Nat := self.val.toNat
  def asUsizeUntagged (self : LazyStateID) : Nat := self.asUsizeUnchecked &&& MAX
  def isTagged (self : LazyStateID) : Bool := self.asUsizeUnchecked > MAX
  def isUnknown (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_UNKNOWN > 0
  def isDead (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_DEAD > 0
  def isQuit (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_QUIT > 0
  def isStart (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_START > 0
  def isMatch (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_MATCH > 0
  ```
  `Leangrep/RegexAutomata/Hybrid/Search.lean` (6):
  ```lean
  def step (dfa : DFA) (sid : LazyStateID) (byte : UInt8) («at» : Nat) :
  def initFwd (dfa : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  def initRev (dfa : DFA) (input : Input) : LazyM MatchError LazyStateID :=
  def fwdFinish (dfa : DFA) (input : Input) (sid : LazyStateID) (mat : Option HalfMatch) :
  def findFwd (dfa : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) :=
  def trySearchFwd (self : DFA) (input : Input) : LazyM MatchError (Option HalfMatch) := do
  ```
  `Leangrep/RegexAutomata/Util/Alphabet.lean` (2):
  ```lean
  def get (self : ByteClasses) (byte : UInt8) : UInt8 := self.classes[byte.toNat]!
  def isEmpty (self : ByteSet) : Bool := self.bits == 0
  ```
  `Leangrep/RegexAutomata/Util/Search.lean` (7; the first six in `namespace Input`):
  ```lean
  def getSpan (self : Input) : Span := self.span
  def getAnchored (self : Input) : Anchored := self.anchored
  def getEarliest (self : Input) : Bool := self.earliest
  def start (self : Input) : Nat := self.span.start
  def «end» (self : Input) : Nat := self.span.end
  def isDone (self : Input) : Bool := self.span.start > self.span.end
  def new (pattern : PatternID) (offset : Nat) : HalfMatch := { pattern, offset }
  ```
  `Leangrep/RegexAutomata/Util/Start.lean` (1) and `Leangrep/RegexSyntax/Hir.lean` (1):
  ```lean
  def fromInputForward (input : Input) : Config :=
  def isEmpty (self : LookSet) : Bool := self.bits == 0
  ```
  So `step`, for one, becomes:
  ```lean
  /-- `dfa.next_state(cache, sid, byte).map_err(|_| gave_up(at))`. -/
  @[inline]
  def step (dfa : DFA) (sid : LazyStateID) (byte : UInt8) («at» : Nat) :
  ```
- The module header (CLAUDE.md rule 5; a comment). In
  `Leangrep/RegexAutomata/Hybrid/Search.lean`, add this bullet as the last of "Deliberate
  differences from Rust:", directly above the header's closing `-/`:
  ```
  - `@[inline]` (P18.3a) on what one search calls once or a few times: here `step`, `initFwd`,
    `initRev`, `fwdFinish`, `findFwd` and `trySearchFwd`; in `Hybrid/Dfa.lean` the cache's
    `searchStart`, `searchUpdate` and `searchFinish`, `getCachedStartId`, `nextState`,
    `nextEoiState`, `startState`, `startStateForward`, `startStateReverse`, `matchPattern`,
    `patternLen` and `SearchProgress.len`; the eight accessors of `LazyStateID`; `Input`'s six
    getters and `HalfMatch.new`; `ByteClasses.get` and `ByteSet.isEmpty`;
    `Start.Config.fromInputForward`; `LookSet.isEmpty`. Called and not inlined, a helper in `LazyM`
    returns its result in an `Except` in a pair with the cache, and an accessor is a call into
    another module's object file. No definition changes.
  ```
- Check the edit: `/usr/bin/grep -c -x '@\[inline\]' FILE` prints 12 for
  `Leangrep/RegexAutomata/Hybrid/Dfa.lean`, 8 for `Hybrid/Id.lean`, 6 for `Hybrid/Search.lean`, 2
  for `Leangrep/RegexAutomata/Util/Alphabet.lean`, 7 for `Util/Search.lean`, 1 for
  `Util/Start.lean` and 1 for `Leangrep/RegexSyntax/Hir.lean` (each prints 0 before);
  `git diff --stat` lists the seven files with 37 + 9 insertions and no deletion.
- Check that the compiler did it (the time alone could come from elsewhere), after `lake build`:
  `/usr/bin/grep -c 'LazyStateID_isTagged(' .lake/build/ir/Leangrep/RegexAutomata/Hybrid/Search.c`
  prints 7 before the task and 0 after, and the same command with `Hybrid_Cache_searchUpdate(`
  prints 5 before and 0 after: the generated C of the searches no longer calls either. If one
  still prints its first number, an attribute is missing or misplaced: check the seven counts.
- The four commands. Expected: `lake build` "Build completed successfully (441 jobs)" (every
  proof compiles); `lake test` 74 summary lines that sum to 732,437 passed, 0 failed, 25,968
  skipped, as before the task; `scripts/difftest.sh`
  `difftest-selftest: 26 passed, 0 failed` and `difftest: 2838 passed, 0 failed`;
  `scripts/lint.sh` `lint: ok`.
- The gate (the step's gate, `X` = `a`). Target cases: `one_every_line`,
  `one_only_matching_dense`. Session 222 saw (best of five, ms, the best of five passes; base
  sha256 `73354a300d935678`, new `43538b2d89d10579`; the binary grows by 43,856 bytes. The build
  is reproducible on this machine, so a binary with another sha256 was built from another text or
  toolchain: compare `git diff` with the task before running the gate. The times are those of
  `31219050b9b31932`, the same text without the header bullet: the nine lines of comment move the
  line numbers in two `panic!` messages of `Hybrid/Search.lean` and nothing else of the generated
  C, and the two binaries timed the same on the target cases):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_files | 17 | 16 | -5.9% |
  | tree_re_literal_suffix | 44 | 42 | -4.5% |
  | one_literal_casei | 20 | 19 | -5.0% |
  | one_literal_word | 16 | 15 | -6.2% |
  | one_every_line | 494 | 411 | -16.8% |
  | one_only_matching | 40 | 38 | -5.0% |
  | one_multiline | 21 | 20 | -4.8% |
  | one_dense_captures | 104 | 99 | -4.8% |
  | one_needles_dense | 53 | 50 | -5.7% |
  | compile_words_100 | 8 | 7 | -12.5% |
  | one_only_matching_dense | 697 | 600 | -13.9% |

  Record a failed gate under rules 3 and 4 even if the generated code matches the prototype.
- Done when: the seven counts are 12, 8, 6, 2, 7, 1 and 1; the two counts in the generated C are
  0; the four commands pass with the numbers above; rules 3 and 4 pass; the header bullet is in `Hybrid/Search.lean`; PROGRESS.md (on the branch) has
  both gate tables. PORT_MAP.md: add `P18.3a` to the task column of the rows of `hybrid/dfa.rs`,
  `hybrid/id.rs`, `hybrid/search.rs`, `util/alphabet.rs`, `util/search.rs`, `util/start.rs`
  (regex-automata) and `hir/mod.rs` (regex-syntax).

### P18.3b `[ ]` The fast path's loop as a recursion: `matchByLineFastGo`, proved equal to `matchByLineFast` (the rewrite; waits for Q-33)
- Depends on: P18.3a (`[x]`, or dropped by rule 4), **and the user's answer to DECISIONS.md Q-33**.
  *A-35 answered Q-33 yes, after P18.3c*: P18.3b is built by the late path below, after P18.4c, from
  the `main` P18.4c leaves, and judged by the protocol of "Paired timing" since A-35. With P18.4a
  merged by P18.4c the base binary is `022f51a8cc1fd16a` and the binary after P18.3b
  `4768ba426950602a` (P18.4's worktree paragraph); the job count and the totals are the base's plus
  this task's (one job, six checks: with P18.4a, 442 jobs and 732,447 passed; difftest 2865).
  Without that answer this task is not the next task: go on to P18.3c. If the answer is no, mark
  the task `[x]` with the words "not built (Q-33)" added to its title. If approval arrives after P18.3c, create a fresh branch and worktree from the
  current committed `main` (`git worktree add -b p18.3b-late ../leangrep-p18.3b-late main`).
  Use P18.3's reference and Lake setup with this path, build and save that binary as both
  `.lake/p18.3/base` and `.lake/p18.3/before-b`. Apply only P18.3b on this branch. Inspect
  `git diff main...HEAD` after committing, including records, to verify that rejected work
  is absent. Repeat P18.3c on this branch, substituting its path and branch for the originals
  throughout, using only P18.3b's targets. Update the existing rule 7 record for the retained
  binary. Preserve the original branch and its decision.
- Files: `Leangrep/Searcher/Core.lean`, `Tests/SearcherGlue.lean`, new
  `LeangrepProofs/Searcher/Core.lean`, `LeangrepProofs.lean` (one import).
- `Core.matchByLineFast` (`Leangrep/Searcher/Core.lean`) is the loop of the fast path:
  `for _ in [0:buf.size + 1] do`, one round for each matching line. The compiler turns the body
  into a closure and each round's result into tuples (finding 4). The task adds
  `matchByLineFastGo`, the same loop as a recursion on the fuel, proves that with the fuel
  `buf.size + 1` it is `matchByLineFast buf`, and makes `matchByLine` call it. `matchByLineFast`
  keeps its body and stays in the port as the specification; it loses the word `private`, so
  that the theorem can name it.
- Step 1, the definitions. In `Leangrep/Searcher/Core.lean`:
  - in the line
    `private def matchByLineFast (buf : ByteArray) : CoreM M Cache S m FastMatchResult := do`
    delete the word `private` and the space after it; nothing else of the function changes;
  - directly above the line
    ``/-- Search `buf` from `pos`, line by line; `false` means the search must stop. -/``
    insert (they compiled as printed):
  ```lean
  /-- The end of `matchByLineFast`, after its loop: the after context up to the end of the buffer,
  then whether the search goes on. -/
  def matchByLineFastTail (buf : ByteArray) : CoreM M Cache S m FastMatchResult := do
    if !(← afterContextByLine buf buf.size) then return .stop
    let c ← get
    if c.hasExceededMatchLimit && c.afterContextLeft == 0 then return .stop
    setPos buf.size
    return .«continue»

  /-- `matchByLineFast` with its loop written as a recursion on the loop's fuel: one round for each
  matching line (or each run of lines that do not match, with `--invert-match`), then
  `matchByLineFastTail`. `matchByLine` calls it with the fuel `buf.size + 1`, and it is then equal
  to `matchByLineFast` (`LeangrepProofs/Searcher/Core.lean`, `matchByLineFastGo_eq`). A `for` loop
  in this monad is compiled with a closure for its body and a tuple for each round's result; the
  recursion is a jump (PLAN.md P18.3b). -/
  def matchByLineFastGo (buf : ByteArray) : Nat → CoreM M Cache S m FastMatchResult
    | 0 => matchByLineFastTail buf
    | fuel + 1 => do
      let c ← get
      if c.pos ≥ buf.size then matchByLineFastTail buf
      else if c.config.stopOnNonmatch && c.hasMatched then return .switchToSlow
      else
        -- Read before the matcher call, so that `c` does not hold the core (and its cache) during it.
        let maxContext := c.config.maxContext
        if c.config.invertMatch then
          if !(← matchByLineFastInvert buf) then matchByLineFastTail buf
          else matchByLineFastGo buf fuel
        else
          match ← findByLineFast buf with
          | none => matchByLineFastTail buf
          | some line =>
            modify ({ · with hasMatched := true })
            incrementCount
            if maxContext > 0 then
              if !(← afterContextByLine buf line.start) then return .stop
              if !(← beforeContextByLine buf line.start) then return .stop
            setPos line.end
            if !(← sinkMatched buf line) then return .stop
            matchByLineFastGo buf fuel

  ```
  (the block ends with an empty line, so that one stands between it and the doc comment below).
  `matchByLine` is untouched in this step, so the binary does what it did.
- Step 2, run first (rule 3). Paste this block into `Tests/SearcherGlue.lean` directly above the
  line `def run : TestM Unit := do`, and add the line `  matchByLineFastGoChecks` as the last line
  of `run` (after the line that starts `    checkEq "regression_2260"`, two spaces of
  indentation). It runs both loops in `Id` on the same core and compares the result, the sink's
  output and the search state. It typechecks and passes as printed (session 222 ran it on the
  tree after step 4; it calls the two loops themselves and not `matchByLine`, so step 4 does not
  change what it prints):
  `lake test -- searcher-glue` prints
  `  [matchByLineFastGo] 1440 comparisons (1297 continue, 490 of them with output, 103 stop, 40 switchToSlow)`
  and `searcher-glue: 845 passed, 0 failed, 0 skipped` (839 before: six checks).
  ```lean
  /-- PLAN.md P18.3b (run first): `Core.matchByLineFastGo buf (buf.size + 1)`, the fast path's loop as
  a recursion, does what `Core.matchByLineFast buf`, the `for` loop, does: the same result, the same
  events at the sink and the same search state. Both run in `Id` on the same core, a new one whose
  position is each line start of the buffer, for six patterns, ten searcher configurations (invert,
  context, a match limit, no line numbers, `stopOnNonmatch`) and eight buffers. -/
  def matchByLineFastGoChecks : TestM Unit := do
    let summary (r : Except SinkError (FastMatchResult ×
        Core GrepRegex.RegexMatcher GrepRegex.RegexCache KitchenSink)) : String :=
      match r with
      | .error e => s!"error {e}"
      | .ok (res, c) =>
        s!"{repr res} pos {c.pos} count {c.count} matched {c.hasMatched} line {c.lineNumber} " ++
        s!"after {c.afterContextLeft} visited {c.lastLineVisited} counted {c.lastLineCounted} " ++
        s!"sunk {c.hasSunk} offset {c.absoluteByteOffset} out {c.sink.out.toList}"
    let configs : List Config := [{}, { invertMatch := true }, { afterContext := 1 },
      { beforeContext := 1, afterContext := 2 }, { maxMatches := some 2 },
      { maxMatches := some 1, afterContext := 1 }, { lineNumber := false }, { stopOnNonmatch := true },
      { invertMatch := true, maxMatches := some 2 }, { invertMatch := true, beforeContext := 1 }]
    let bufs : List String := ["", "a\n", "b\n", "a\nb\na\n", "b\na\nb\nb\na\nc\n", "a", "\n\n",
      "ab\ncd\nab\n"]
    let mut comps := 0
    let mut diffs := 0
    let mut conts := 0
    let mut stops := 0
    let mut slows := 0
    let mut events := 0
    for pattern in ["a", "", "zzz", "^b", "a|c", "\\w+"] do
      match GrepRegex.RegexMatcher.newLineMatcher pattern with
      | .error e => fail "searcher-glue/matchByLineFastGo" s!"{pattern}: {e}"
      | .ok matcher =>
        for cfg in configs do
          let searcher := cfg.build
          for text in bufs do
            let buf := text.toUTF8
            for pos in [0:buf.size + 1] do
              if pos == 0 || buf[pos - 1]! == '\n'.toUInt8 then
                let core : Core GrepRegex.RegexMatcher GrepRegex.RegexCache KitchenSink :=
                  { Core.new searcher matcher (Matcher.newCache matcher) KitchenSink.new false with pos }
                let a := Id.run ((Core.matchByLineFast buf).run core).run
                let b := Id.run ((Core.matchByLineFastGo buf (buf.size + 1)).run core).run
                comps := comps + 1
                match a with
                | .ok (.«continue», c) =>
                  conts := conts + 1
                  if c.sink.out.size > 0 then events := events + 1
                | .ok (.stop, _) => stops := stops + 1
                | .ok (.switchToSlow, _) => slows := slows + 1
                | .error _ => pure ()
                if summary a != summary b then
                  diffs := diffs + 1
                  fail "searcher-glue/matchByLineFastGo"
                    s!"{repr pattern} {repr cfg} {repr text} pos {pos}: {summary a} != {summary b}"
    IO.println s!"  [matchByLineFastGo] {comps} comparisons ({conts} continue, {events} of them with output, {stops} stop, {slows} switchToSlow)"
    checkEq "searcher-glue/matchByLineFastGo/differences" diffs 0
    for (k, n, floor) in [("comparisons", comps, 1000), ("results continue", conts, 500),
        ("searches with output", events, 300), ("results stop", stops, 50),
        ("results switchToSlow", slows, 20)] do
      check s!"searcher-glue/matchByLineFastGo/covers {k}: {n}, at least {floor}" (n ≥ floor)
  ```
- Step 3, the theorems. New file `LeangrepProofs/Searcher/Core.lean`, whole as printed here (it
  compiled as printed, guards included, on the tree after step 4; it is about the two loops and
  does not name `matchByLine`, so it compiles before step 4 too); in `LeangrepProofs.lean` add
  the line `import LeangrepProofs.Searcher.Core` directly above
  `import LeangrepProofs.Searcher.Lines`. `lake build` passes (442 jobs: one more). The proof
  is an induction on the list the `for` runs over; in the step, one `bind_congr` for each action
  of a round and one `cases` for each `Bool` or `Option` it returns:
  ```lean
  import Leangrep.Searcher.Core
  import LeangrepProofs.Basic

  /-!
  # Proofs about `Leangrep/Searcher/Core.lean` (PLAN.md P18.3b)

  `Core.matchByLineFast` is the loop of the searcher's fast path: one round for each matching line
  (or each run of lines that do not match, with `--invert-match`), written as a `for` over the
  loop's fuel. `Core.matchByLineFastGo` is the same loop as a recursion on that fuel, which is what
  `matchByLine` calls. `matchByLineFastGo_eq` says that with the fuel `matchByLine` gives it, it is
  `matchByLineFast`: the same action in the searcher's monad, for any lawful monad under it, any
  matcher and any sink. `matchByLineFastGo_eq_io` is that statement for `IO`, the monad the search
  runs in: core has no `LawfulMonad` instance for it in this toolchain, so the module proves one
  (`instLawfulMonadEST`, `instLawfulMonadEIO`: `EST` is a function of the state, and its three laws
  hold by cases on the result).

  Main theorems: `matchByLineFastGo_eq`, `matchByLineFastGo_eq_io`.
  -/

  /-- `EST ε σ`, which `EIO` and `IO` are made of, is a lawful monad: `bind` runs the first action
  and looks at its result, so each law holds by cases on that result. -/
  instance Leangrep.Proofs.instLawfulMonadEST {ε σ : Type} : LawfulMonad (EST ε σ) :=
    LawfulMonad.mk' (EST ε σ)
      (id_map := by
        intro α x
        funext s
        show EST.bind x (EST.pure ∘ id) s = x s
        unfold EST.bind
        cases x s <;> rfl)
      (pure_bind := by intros; rfl)
      (bind_assoc := by
        intro α β γ x f g
        funext s
        show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
        unfold EST.bind
        cases x s <;> rfl)

  /-- `EIO ε` is `EST ε IO.RealWorld`, so `IO`, which is `EIO IO.Error`, is a lawful monad. -/
  instance Leangrep.Proofs.instLawfulMonadEIO {ε : Type} : LawfulMonad (EIO ε) :=
    inferInstanceAs (LawfulMonad (EST ε IO.RealWorld))

  namespace Leangrep.Searcher.Core

  variable {M Caps MErr Cache S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    [Matcher M Caps MErr Cache] [ToString MErr] [Sink S m]

  /-- The recursion `matchByLine` calls is the `for` loop of `matchByLineFast`. By induction on the
  list the loop runs over (its elements are not read): an empty list leaves `matchByLineFastTail`,
  and one more element is one more round, the same on both sides branch by branch. -/
  theorem matchByLineFastGo_eq (buf : ByteArray) :
      matchByLineFastGo (M := M) (Cache := Cache) (S := S) (m := m) buf (buf.size + 1) =
        matchByLineFast buf := by
    unfold matchByLineFast
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    generalize hl : List.range' 0 ((buf.size + 1 - 0 + 1 - 1) / 1) = l
    have hlen : buf.size + 1 = l.length := by rw [← hl]; simp
    rw [hlen]
    clear hl hlen
    induction l with
    | nil =>
      simp only [List.forIn_nil, pure_bind, List.length_nil, matchByLineFastGo, matchByLineFastTail]
    | cons x xs ih =>
      simp only [List.forIn_cons, List.length_cons, matchByLineFastGo, bind_assoc]
      apply bind_congr
      intro c
      rw [ih]
      simp only [matchByLineFastTail]
      by_cases h1 : c.pos ≥ buf.size
      · simp [h1]
      · by_cases h2 : (c.config.stopOnNonmatch && c.hasMatched) = true
        · simp [h1, h2]
        · by_cases h3 : c.config.invertMatch = true
          · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, bind_assoc]
            apply bind_congr
            intro b
            cases b <;> simp
          · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, bind_assoc]
            apply bind_congr
            intro o
            cases o with
            | none => simp
            | some line =>
              simp only [bind_assoc]
              apply bind_congr
              intro _
              apply bind_congr
              intro _
              by_cases h4 : c.config.maxContext > 0
              · simp only [h4, ↓reduceIte, bind_assoc]
                apply bind_congr
                intro b1
                cases b1
                · simp
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                  apply bind_congr
                  intro b2
                  cases b2
                  · simp
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                    apply bind_congr
                    intro _
                    apply bind_congr
                    intro b3
                    cases b3 <;> simp
              · simp only [h4, ↓reduceIte, bind_assoc]
                apply bind_congr
                intro _
                apply bind_congr
                intro b3
                cases b3 <;> simp

  /-- info: 'Leangrep.Searcher.Core.matchByLineFastGo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms matchByLineFastGo_eq

  /-- `matchByLineFastGo_eq` for `IO`, the monad `Core/Search.lean` runs the searcher in. -/
  theorem matchByLineFastGo_eq_io {M Caps MErr Cache S : Type} [Matcher M Caps MErr Cache]
      [ToString MErr] [Sink S IO] (buf : ByteArray) :
      matchByLineFastGo (M := M) (Cache := Cache) (S := S) (m := IO) buf (buf.size + 1) =
        matchByLineFast buf :=
    matchByLineFastGo_eq buf

  /-- info: 'Leangrep.Searcher.Core.matchByLineFastGo_eq_io' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms matchByLineFastGo_eq_io

  end Leangrep.Searcher.Core
  ```
- Step 4, the call. In `matchByLine` (the last definition of `Leangrep/Searcher/Core.lean`),
  replace the line
  ```lean
      match ← matchByLineFast buf with
  ```
  by
  ```lean
      match ← matchByLineFastGo buf (buf.size + 1) with
  ```
  Nothing else changes. `lake test -- searcher-glue` prints the same line and 845 passed.
- The module header (a comment). In `Leangrep/Searcher/Core.lean`, add this bullet as the last of
  "Deliberate differences from Rust:", directly above the header's closing `-/`:
  ```
  - `matchByLine` calls `matchByLineFastGo` (P18.3b), the loop of `matchByLineFast` as a recursion
    on its fuel: a `for` in this monad is compiled with a closure for its body and tuples for each
    round's result, once for each matching line. `matchByLineFast` stays as the specification, and
    `LeangrepProofs/Searcher/Core.lean` proves the two equal (`matchByLineFastGo_eq`).
  ```
- Check that the compiler did it:
  `/usr/bin/grep -c 'Core_matchByLineFastGo___at_' .lake/build/ir/Leangrep/Core/Search.c` prints
  0 before the task and a number above 0 after step 4 (132 in session 222): the generated C of
  `search` then holds its own copies of the recursion for each sink.
- The four commands. Expected: `lake build` "Build completed successfully (442 jobs)"; `lake
  test` 74 summary lines that sum to 732,443 passed, 0 failed, 25,968 skipped (six more:
  `searcher-glue` 845); `scripts/difftest.sh` and `scripts/lint.sh` as in P18.3a.
- The gate (`X` = `b`): rule 3 as in the step's gate, and for the gain the
  strict 8% threshold of rule 4, on the target cases `one_every_line` and
  `one_count_dense`. Session 222 saw (the best of five passes; base `43538b2d89d10579`, new
  `14b7439b47272c64`, and without the two header bullets `31219050b9b31932` and
  `f0d3409ccb49eeb9`, the binaries these times are of; the binary is 16,088 bytes smaller;
  `compile_words_100` is one millisecond of a case under 13 ms, which the step's gate settles by
  paired batches):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_files | 16 | 17 | +6.2% |
  | one_literal_word | 15 | 16 | +6.7% |
  | one_every_line | 411 | 383 | -6.8% |
  | one_multiline | 20 | 21 | +5.0% |
  | compile_words_100 | 7 | 8 | +14.3% |
  | one_count_dense | 75 | 69 | -8.0% |
  | one_count_matches_dense | 353 | 336 | -4.8% |
  | one_count_invert_dense | 138 | 144 | +4.3% |

- Done when: `matchByLineFastGo_eq` and `matchByLineFastGo_eq_io` are proved as printed, each
  with its guard; `matchByLine` calls `matchByLineFastGo`; `lake test -- searcher-glue` prints the
  `[matchByLineFastGo]` line and 845 passed; the `grep -c` above prints more than 0; the four
  commands pass; the gate holds; the header bullet is there; PROGRESS.md has both gate tables.
  PORT_MAP.md: add `P18.3b` to the task column of the `searcher/core.rs` row and to its notes
  "`matchByLine` calls `matchByLineFastGo`, the fast path's loop as a recursion, proved equal to
  `matchByLineFast` (P18.3b)". PLAN.md "The library" (Phase 13): add the line
  `LeangrepProofs/Searcher/Core.lean                 P18.3b`.

### P18.3c `[x]` The step's table, the merge, and rule 7 (rules 5, 6 and 7)
- Depends on: P18.3a, `[x]` or dropped by rule 4 (in the worktree's PLAN.md); P18.3b either
  `[x]`, dropped, "not built (Q-33)", or still waiting for the user's answer.
- Step 1. Run the rule 6 paired timing protocol in the active step worktree using
  `.lake/p18.3/base` and the final candidate. Save both tables and all raw logs.
- Step 2. Merge if at least one target (the targets of retained P18.3 tasks) passes rule 4
  and all cases pass rule 3. If all port tasks were dropped, record “not merged.”

- Step 3, the records, in the worktree, committed to `p18.3`: mark this task `[x]`; a
  PROGRESS.md entry with the whole table, its two lines of geometric means, each run's `uptime`,
  both sha256 and the decision with its reason; in "Performance notes", one line under "Phase 18,
  the starting point" with the two geometric means after the step, and in the note "No selective
  literal" one sentence: a short search through the lazy DFA makes about 10 small allocations
  after P18.3a (14 before), and what is left is in DECISIONS.md PR-22. Show the user the whole
  table in the session's last message.
- Step 4. Apply rule 7 to the retained binary. For a merge use the candidate, for a drop
  use the base. Record its hash and divide its pooled `one_every_line` mean by the rg mean
  from the corresponding batches. Above 5.0, set `LEANGREP` to that binary, run
  `scripts/bench.sh -P 3 one_every_line`, and record a proposal and question with the profile
  and supplementary controls. Otherwise record the measured ratio.
  Specify a stoppable fold which delivers candidates in order. Require equivalence through
  the consumed prefix, including emitted events, cache at stop, first error and switch to slow
  search. Cover a first-line hit under `-m1` followed by a matcher error, binary quit, sink
  refusal and a dense buffer. Bound auxiliary storage independently of the number of discarded
  candidates. The 38.3% profile share predicts roughly 8 times rg only if the other costs stay
  fixed. Measure allocation and time across the searcher and sink as well.

- Step 5a, if the decision is to merge: in the main checkout (the only commands of the step that
  run there, with step 5b's), `git merge --no-ff p18.3`. A conflict in PLAN.md, PROGRESS.md or
  DECISIONS.md (a session on `main` planned another step meanwhile) is resolved by keeping both
  sides, PROGRESS.md's entries in merge order with the later ones renumbered. Then, in the main
  checkout, the four commands (the numbers of the last task built) and `sha256sum .lake/build/bin/leangrep`
  (the sha256 of the worktree's binary). Do not push. The worktree and the branch stay.
- Step 5b, if not: nothing of the port is merged and the branch `p18.3` is kept. In the main
  checkout, mark the tasks that were built and P18.3c `[x]` with the words "not merged" added to each title, add a
  PROGRESS.md entry with the table and the reason (copied from the branch's entry), carry step
  4's retained-binary decision into the main records, including the proposal and question
  when triggered, and commit the records to `main`.
- Done when: PROGRESS.md on `main` has the 54-row table with both lines of geometric means and
  the decision; DECISIONS.md on `main` has rule 7's proposal and its question, or PROGRESS.md the
  line that rule 7 asks nothing; on a merge, `git log --oneline -1 main` is the merge commit, the
  four commands pass in the main checkout and `git status --porcelain` there is empty; the user
  has seen the table.

### P18.4 Two needle items (a step of two tasks: P18.4a and P18.4b; the second item is not planned)

Planned in session 223 from session 220's brief (PR-20 candidate 3, the cheap route; A-29 answer
5; DECISIONS.md A-32 has the request and the readings). The measurements came first: a detached
worktree at `11af777` with P18.1's two insertions in `scripts/bench.sh`, P18.2's four port tasks
and P18.3a applied (the tree after P18.3a, binary `43538b2d89d10579`, as PLAN.md P18.3a prints
it), each variant built by `lake build leangrep` and timed by `scripts/bench.sh -n 5 -t 300`,
every row `ok`. PROGRESS.md session 223 has the runs. The files are kept in
`/home/semar/.cache/leangrep-baselines/phase18-p18.4/` (`plan/` the text below as files and
patches, `runs/` the outputs, `bin/` the binaries): evidence, not a dependency. The tasks need only
this file. A block below is indented with the list it stands in: remove that indentation when
pasting, from every line of the block (in `needles.sh` also from the lines inside the quoted
file).

**The step is built after P18.3c**, on the `main` that P18.3c leaves (file order, A-29). It
changes no file that P18.2 or P18.3 change: P18.4a was also applied to `11af777`, a tree without
them, where it builds and its checks pass (the binary goes from `2ffda6f051baf479` to
`e5fcafbcabd17242`). So if P18.2e or P18.3c ended "not merged", or P18.3b was built, the text
below applies as it is; the job counts and test totals differ as the task says, and the tables'
times are not predictions: the gate decides as written.

**What the measurements found.**

1. **`verify` is a closure and boxed numbers around one byte comparison.** `RabinKarp.verify`
   compares a candidate with its needle by `pat.size.all fun j _ => hay[pos + j]! == pat[j]!`.
   Compiled, that is `Nat.allTR.loop` calling a closure for each byte, each read checked, each
   index a boxed `Nat` (read in the generated C). `one_needles_long` (two needles of 60 bytes,
   `e` and space: 26.1% of the bytes of `one.txt` are one or the other, each such position is a
   candidate, and inside a run of spaces every position compares to the run's end), 261 samples
   in 3 runs on the base: `Nat.allTR.loop` 37.5% flat, `verify` 15.3%, `checkGroup` 11.9%,
   `findSkipFrom` 29.9%.
2. **A loop over machine words takes 30% off that case; a loop over `Nat` indices 9%.** Two
   forms were built. With `Nat` indices and unchecked reads (`hay[pos + j]'h`),
   `one_needles_long` went from 92 to 82 ms. With `USize` indices and `uget` (P18.4a's
   `verifyGo`), to 64 ms (65 of 93 in the step's table below). After it the case is 5 times rg: `findSkipFrom` 43.9% flat of
   187 samples, `verify` with the loop compiled into it 33.7%, `checkGroup` 11.8%.
   What is left is the number of candidates, not the comparison.
3. **Above 64 needles the rolling scan is 2.7 times slower than the regex engine with no
   prefilter** (the brief's second item). `Skip.new` gives no table for more than 64 needles,
   and `Choice.find` then runs `findAt`, the rolling scan: a hash update and a bucket lookup for
   each byte. Best of seven, ms, `-c -F -f LIST one.txt` (rg; the base; the base with
   `rabinKarpNew` returning `none` when there is no table, which is the brief's rule): 101 words
   (`words100.txt`) 31, 157, 57; 130 words 32, 160, 58; 250 words 33, 193, 75; 100 words of 9
   bytes or more 31, 154, 55.
4. **Which sets those are.** In the binary a set of more than 64 needles reaches
   `rabinKarpNew` only as the exact prefix literals of a pattern, 65 to 250 of them (read in
   `Seq.optimizeByPreference`, `Leangrep/RegexSyntax/Hir/Literal.lean`): a sequence that is cut
   ends with 64 literals or fewer, or with literals of one byte, which are a `byteSet`; the exact
   sequence comes back only when the cut one is too short (two bytes or less) or still above
   64; and above 250 literals the extractor gives up. With no look-around and no capture group
   such a pattern is `meta`'s `Pre`: the prefilter is the whole search and no NFA is built
   (`-F -f` lists, alternations of literals). With one (`-w`) it is `Core`, and the set is its
   prefilter. Read from `--regex-size-limit 0`, under which only a `Pre` builds, on rg and on the
   base alike: lists of 101, 130 and 250 words of this corpus search, lists of 61, 65 and 251
   words fail (they are `Core`). rg has the same bound: its Teddy takes at most 64 needles
   (`aho-corasick-1.1.4/src/packed/teddy/builder.rs:113`), and above it `Choice::new` goes on to
   Aho-Corasick (`regex-automata-0.4.15/src/util/prefilter/mod.rs:623`), which is P18.6.
5. **What `Choice.new` returning `none` changes upstream** (the brief's question): three costs.
   With no prefilter `Pre.fromPrefixes` is `none`, so `strategyNew` builds `Core`: the forward
   and the reverse NFA, the PikeVM and the lazy DFA, for a pattern that had none of them.
   - *Start-up.* Best of seven on the empty file, ms (the base, then with the rule): 101 words
     6.9, 8.4; 130 words 7.4, 8.6; 250 words 8.1, 11.3. `compile_words_100`, medians of 20 runs
     in three paired rounds: 8, 8, 8 against 10, 11, 10: 24% slower, informational under the 30 ms baseline floor. With
     the rule `Core.new` is 43.0% inclusive of that case (179 samples, 40 runs),
     `Compiler.compile` 40.2%.
   - *`--regex-size-limit`* (DECISIONS.md D-026, closed in session 145). The NFA is built under
     the limit. `--regex-size-limit 0 -c -F -f words100.txt one.txt` prints `5393` on rg and on
     the base, and with the rule fails with `compiled regex exceeds size limit of 0`, exit 2
     (also with `1K` and `10K`; `100K` is enough). The port would differ from rg again.
   - *A word list under `-w`.* The set is then `Core`'s prefilter, and it is what keeps the
     search off the PikeVM: under a Unicode word boundary the lazy DFA gives up at a byte that
     is not ASCII (PR-20, finding 5), and the PikeVM then runs from the prefilter's next
     candidate. With no prefilter it runs over everything. `-c -w -F -f words100.txt one.txt`,
     best of seven: rg 33 ms, the base 198, with the rule 775. The same words
     between ASCII boundaries (`(?-u:\b)`): 165 and 53, so it is the Unicode boundary. No bench
     case has this shape, so no gate would have seen it.
   - *Also.* With a `--dfa-size-limit` too small for the lazy DFA (`0`, `1K`, `100K`) the
     search runs on the PikeVM: the same output, 276 to 347 ms where the base takes 29 (2 MB).
   - *Not changed.* `isAccelerated` is false before and after (`.rabinKarp` is not fast, `Core`
     without a prefilter is not accelerated), so grep-regex's inner literals are decided as
     before. globset's prefix and suffix strategies build their own `RabinKarp` with `new` and
     `newSuffix` and call `prefixIds` and `suffixIds`: `rabinKarpNew` is not on their path.
     `findAt_spec`, `matchAt_spec`, `findAtSkip_eq`, `Choice.find_exact` and
     `Choice.find_sound_skip` are about what `Choice.new` returns: they compile as stated with
     the rule (one private lemma, `rabinKarpNew_eq`, needs a new proof).
6. **What did not work for those sets.** The skip scan with no bound on the needles
   (`Skip.new` without its test of 64), which keeps a `Pre` a `Pre`: 101 words 157 to 131 ms,
   250 words 193 to 160, but 100 words of 9 bytes or more 154 to 320 (229 with P18.4a's loop): a
   window that long is verified needle by needle at about half of all positions.
7. **Where the linker puts the skip scan decides up to 10% of its cases.** The first form of
   P18.4a's `verify` (the same loop, behind `pos + pat.size ≤ stop && if h : … then … else …`)
   made two controls slower: medians of 20 runs in three paired rounds, `one_literal_casei` 22,
   21, 21 ms before and 22, 23, 23 after, `one_needles_dense` 57, 54, 56 and 57, 57, 59.
   `perf stat -e instructions:u,cycles:u` (the least cycles of 10 to 15 runs) shows that it is
   not the code: fewer instructions (187.66 to 186.98 million; 575.2 to 566.4) and more cycles
   (57.6 to 63.1 million; 201.5 to 210.7). That `verify` is 336 bytes longer than the old one,
   which moves `findSkipFrom`, the function that holds the scan's loop, from an address that is
   16 modulo 64 to one that is 32. A build with a different `verify` at 32 (the `Nat` loop of
   finding 2) has the same 62.8 million; builds at 16 or 48 have 57.2 to 58.3 (PROGRESS.md
   session 223 has the ten builds). The form P18.4a prints is 288 bytes longer and puts the
   function at 48, on the base with P18.3b too. Base against it, the least cycles of 10 runs:
   `one_literal_casei` 57.3 to 56.7 million cycles, `one_needles_dense` 206.4 to 207.8, `one_alternate` 75.6 to 73.0, `one_alternate_casei` 170.5 to 169.4, and the target `one_needles_long` 383.5 to 261.7. The address also moves with every step before this one: 0 on `main`, 48 after
   P18.2, 16 after P18.3a and after P18.3b. On `main` without those steps P18.4a puts it at 32:
   there `one_literal_casei` goes from 60.3 to 64.1 million cycles, 6%, on fewer instructions. So the skip-scan cases of this phase's tables (`one_literal_casei`, `one_alternate`,
   `one_alternate_casei`, `one_needles_dense`, their `tree_` twins) carry up to 10% that is
   layout, and the time gate measures the resulting binary (see the resolution of Q-35).

**What the step does.** P18.4a writes `verify`'s comparison as a loop over machine words,
`verifyGo`, proves `verify` equal to its former body on every input, and re-proves `verify_iff`
as stated; it also adds 27 differential cases for sets of more than 64 needles, which
`needles.sh` did not have. P18.4b is the step's table and the merge. Best of five, ms, session 223 (three
passes of each binary, the best one; `uptime` load 2.3 to 3.5). The step's target and
controls, and the cases of 54 that move by 4% or more (PROGRESS.md session 223 has all 54):

| case | rg | base | after a | change | after a ÷ rg |
|---|---:|---:|---:|---:|---:|
| tree_files_pipe | 8 | 17 | 18 | +5.9% | 2.2x |
| tree_unicode_greek | 36 | 75 | 72 | -4.0% | 2.0x |
| one_literal_casei | 7 | 20 | 20 | +0.0% | 2.9x |
| one_alternate | 7 | 23 | 23 | +0.0% | 3.3x |
| one_only_matching | 11 | 41 | 39 | -4.9% | 3.5x |
| ml_dense_1m | 8 | 32 | 34 | +6.2% | 4.2x |
| one_miss | 6 | 10 | 11 | +10.0% | 1.8x |
| one_alternate_casei | 10 | 46 | 44 | -4.3% | 4.4x |
| one_needles_dense | 11 | 53 | 53 | +0.0% | 4.8x |
| one_needles_long | 13 | 93 | 65 | -30.1% | 5.0x |
| walk_many_roots | 9 | 20 | 19 | -5.0% | 2.1x |
| walk_ignore_suffix | 9 | 20 | 20 | +0.0% | 2.2x |
| compile_words_100 | 5 | 8 | 8 | +0.0% | 1.6x |
| one_words_100 | 32 | 159 | 151 | -5.0% | 4.7x |

`one_miss` is one millisecond of a 10 ms case: 20 runs in three paired rounds have its median
at 11 ms for both binaries, and `perf stat` 18.07 and 18.03 million cycles.

All 54 cases with GNU grep, the base against the binary after P18.4a, means of five (the table
of rule 6; PROGRESS.md session 223 has it): `one_needles_long` 95.4 to 68.4 ms, after ÷ before
1.014 on the geometric mean (1.017 over the first 47 cases), after ÷ rg 3.52x
(3.21x over the first 47). This archive cannot distinguish noise from regressions: the machine was in use, and the table's line of cases more than 8% slower on the
mean names five (`tree_word`, `tree_unicode_greek`, `tree_unicode_word`, `start_unicode`,
`start_unicode_casei`) that are level in the three passes of best of five.

**The brief's second item is not planned** (DECISIONS.md Q-34 asks the user; PR-23 has it as a
proposal with its variants). "No Rabin-Karp prefilter above 64 needles" is the item A-29's
answer 5 accepted, and it does what the brief expected on its target: `one_words_100`
156 to 58 ms. Measured, it also costs what finding 5 lists: `compile_words_100` 8 to 10 ms (informational under A-34); the difference from rg under
`--regex-size-limit` that D-026 had closed; and a word list under `-w` four times slower, which
the bench does not show. Rule 3, D-026 and the trade of one shape of pattern against another are
the user's, not a plan's. And the item is an interim: rg's own answer above 64 needles is
Aho-Corasick, which P18.6 ports, and which gives such a set a prefilter again (`Pre`, no NFA).
So no task builds it. Its text as first written (the port change, eight edits of the suite,
the repaired lemma and two theorems, `Choice.rabinKarpNew_eq_filter` and
`Choice.rabinKarpNew_none`, all compiled and run on the scratch tree: 441 jobs, 732,447 passed,
2,864 differential cases) is kept with the evidence (`plan/P18.4.v1-with-item2.md`). It is a
draft, not a task: it names the tasks as they then were (P18.4b the item, P18.4c the merge), it
contains the original 26 differential cases, and it ran on the first form of
`verify` (finding 7). A session the user asks to plan the item starts from it; no session
builds from it.

**Rule 1 in this step.** P18.4a rewrites `verify` in place. Its theorem is `verify_eq`: the
function equals its body before the task, written out, for every input and with no hypothesis.
That is possible because the new body keeps the old one as the branch for the inputs the
loop does not take (a `stop` past the haystack; a haystack of `USize.size` bytes or more, which
cannot exist), as `findAtSkip` keeps `findAt` (P13.6). `verify_iff`, the specification every
other theorem of the module reads `verify` through, keeps its statement and is proved from
`verify_eq`; no other proof unfolds `verify`.

**What the step leaves out, with the measurement** (DECISIONS.md PR-23 has these as a proposal;
nothing here waits for it).
- *Sets of 65 to 250 needles*: the brief's second item, above.
- *The candidates of the skip scan.* After P18.4a `one_needles_long` is 65 ms against rg's 13:
  a position whose one tested byte is in the set costs a call of `checkGroup`, a call of
  `verify` for each needle of the group, and their boxed arguments, before the first byte is
  compared. A test of two bytes, or of the window's hash, before the call would remove most
  candidates; it is a new scan, proved against `findAt` as `findAtSkip_eq` was. Not prototyped.
  `one_needles_dense` (4.8 times rg) is the same loop.
- *The start-up of an alternation of literals.* `Core.new` for 101 words costs about 2 ms,
  `Compiler.compile` 40.2% inclusive (finding 5). It is inside `compile_words_1k` (2.8 times
  rg) and `compile_words_10k` (7.4 times) too. P18.5's brief names `LiteralTrie.compile` for its
  plan to weigh.

**The step's worktree and where its records go** (rule 5). Do this once, in the session that
takes P18.4a, with `main` clean and P18.3c `[x]`. Every line is run from the main checkout (the
repository root) and names the worktree by its path; none depends on a `cd` before it (the block
ran as printed in session 223, with a scratch path and `--detach` in place of `-b p18.4`):
```
git worktree add -b p18.4 ../leangrep-p18.4 main
ln -s "$PWD/reference" ../leangrep-p18.4/reference
cp -a .lake ../leangrep-p18.4/.lake
mkdir -p ../leangrep-p18.4/.lake/p18.4
(cd ../leangrep-p18.4 && lake build && sha256sum .lake/build/bin/leangrep)
(cd ../leangrep-p18.4 && cp .lake/build/bin/leangrep .lake/p18.4/base && git status --porcelain)
```
`lake build` there rebuilds nothing, the sha256 is the one of `main`'s binary (PROGRESS.md, the
session of P18.3c; `43538b2d89d10579...` if P18.2 and P18.3a were merged as planned, P18.3b was
not built and no port change came between; `14b7439b47272c64...` with P18.3b: P18.4a then
builds `4768ba426950602a`), and `git status`
prints nothing (`reference` and `.lake` are ignored). `.lake/p18.4/` is not tracked and is not a
session scratchpad: it keeps the base binary and the gate's outputs from one session of the step
to the next.
- **Every command of P18.4a runs in the worktree: write it as
  `cd ../leangrep-p18.4 && COMMAND`, in one call.** A shell that starts each call in the main
  checkout (an agent's does) runs a bare `lake test` on `main`, where it passes on the unchanged
  tree and proves nothing. The paths the task prints (`.lake/p18.4/...`, `Leangrep/...`,
  `scripts/bench.sh`) are relative to the worktree. Edit the files of `../leangrep-p18.4/`, never
  those of the main checkout: before each of the four commands,
  `cd ../leangrep-p18.4 && git status --porcelain` lists the task's files, and
  `git status --porcelain` in the main checkout lists none.
- **Every commit of that task goes to the worktree's branch `p18.4`**: the port change, the
  `[x]` in PLAN.md, the PROGRESS.md entry (numbered as the next session in the worktree),
  PORT_MAP.md. Nothing of them goes to `main` before P18.4b. Do not push.
- **A session that looks for the step's next task reads PLAN.md in the worktree**
  (`git worktree list` shows `../leangrep-p18.4` once it exists): on `main` the marker of P18.4a
  stays `[ ]` until P18.4b.

**Task gate (rules 3 and 4).** Before editing, save the built binary as
`.lake/p18.4/before-a` (the P18.4a base). After the four checks, use that binary
and the candidate in the phase's paired timing protocol. Use the targets named in the task and
the safe rollback procedure above if the gate fails.

For a slower skip-scan control, profile the exact failing case on both binaries with its
original arguments, corpus and output mode. Record cycles, instructions and symbol alignment
when available. Attribute layout as a hypothesis unless independently isolated. Elapsed time
on the candidate remains the merge criterion.

- **What session 223 ran.** The task's table below has its target case, its controls and the
  cases that moved by 4% or more, the best of three passes; the other cases are within 4%
  (PROGRESS.md has all 54). The four commands ran on the tree after P18.4a as a whole.
- Record in PROGRESS.md: the paired timing tables, load readings and both binary hashes.

### P18.4a `[x]` `verify` compares in a loop over machine words: `verifyGo`, proved equal (the rewrite): not merged, dropped by rule 3
- Depends on: P18.3c (`[x]`, merged or not). First do "The step's worktree" above.
- Files: `Leangrep/AhoCorasick/Packed/RabinKarp.lean`, `Tests/AutomataPrefilter.lean`,
  `testdata/diff/needles.sh`, `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`. No new file.
- `RabinKarp.verify` answers "is needle `id` at `hay[pos..]`, ending by `stop`?". Its callers are
  `checkBucket.go` (the rolling scan, `matchAt`, and the skip scan for a short window),
  `checkGroup` (the skip scan), and globset's `prefixIds` and `suffixIds`. The task adds
  `verifyGo`, the comparison as a loop over `USize` indices with unchecked reads, and makes
  `verify` call it when the range `hay[pos..stop]` lies inside the haystack; otherwise `verify`
  is the expression it was. Nothing else in the module changes, and no caller changes.
- Step 1, run first (rule 3), before any change to the port: two checks.
  - The differential cases. The cases of `needles.sh` have at most three needles; the sets
    of more than 64, whose search is the rolling scan (P18.4, finding 4), which calls `verify`
    on every hash hit, have none there. Append an empty line and this block to `testdata/diff/needles.sh`, after its last line.
    `scripts/difftest.sh testdata/diff/needles.sh` prints `difftest: 58 passed, 0 failed` (31
    before: 27 cases), before step 2 and after it:
    ```
    # P18.4a: more than 64 needles that are the whole pattern. The skip table stops at 64 needles
    # (`Skip.new`), so such a set is searched by the rolling scan (`findAt`), as `meta`'s `Pre`; rg
    # searches it with Aho-Corasick (its Teddy stops at 64 too). No case above has more than 64
    # needles. The needles share no first byte: with a common prefix the literal optimizer keeps one
    # byte of it and the set is not the whole pattern. 70 needles a0x to g9x; the same with a needle
    # that is a prefix of others, first and then last (leftmost-first takes the first that matches);
    # 130 needles of four bytes; a match at the first and at the last byte, and across the 64 KiB
    # buffer.
    for l in a b c d e f g; do for d in 0 1 2 3 4 5 6 7 8 9; do printf '%s%sx\n' $l $d; done; done > "$dir/n70.txt"
    { printf 'c4\n'; cat "$dir/n70.txt"; } > "$dir/n71first.txt"
    { cat "$dir/n70.txt"; printf 'c4\n'; } > "$dir/n71last.txt"
    for l in a b c d e f g h i j k l m; do for d in 0 1 2 3 4 5 6 7 8 9; do printf '%s%syz\n' $l $d; done; done > "$dir/n130.txt"
    file many.txt "a0x at the start
    nothing here: a0, 0x, h0x
    -b7x- and g9x, then g9 and c4
    c4 alone, c4x and c4xd5x
    a0yz m9yz n0yz a0y B3YZ
    the end e5x"
    for flags in -n -c -o --column --count-matches; do
      t $flags -F -f n70.txt many.txt
      t $flags -F -f n71first.txt many.txt
      t $flags -F -f n71last.txt many.txt
      t $flags -F -f n130.txt many.txt
    done
    t -n -w -F -f n70.txt many.txt
    t -n -v -F -f n70.txt many.txt
    t -n -i -F -f n130.txt many.txt
    t -o -f n70.txt many.txt
    { head -c 65530 /dev/zero | tr '\0' 'x'; printf 'd3x and k7yz\n'; printf 'tail a9x\n'; } > "$dir/manybig.txt"
    t -n -o -F -f n70.txt manybig.txt
    t -c -F -f n130.txt manybig.txt
    t --regex-size-limit 0 -c -F -f n70.txt many.txt
    ```
    That these lists are searched as the comment says was seen in session 223 with
    `--regex-size-limit 0 -c -F -f LIST`, under which only a pattern that builds no NFA
    searches: each of the four lists searches, on rg and in the port.
  - The suite. In `Tests/AutomataPrefilter.lean`, paste this block and an empty line directly
    above the line `def run : TestM Unit := do`, and add the line `  verifyChecks` as the last
    line of `run` (directly below `  prefilterContracts`, two spaces of indentation). It
    compares `verify` with its body before this task, written out. It typechecks and passes as
    printed, before step 2 and after it: `lake test -- automata-prefilter` prints
    `  [verify] 3232 comparisons (168 true, 18 of them with the needle ending at the haystack's end)`
    and `automata-prefilter: 82346 passed, 0 failed, 0 skipped` (82,342 before: four checks).
    ```lean
    /-- PLAN.md P18.4a (run first): `RabinKarp.verify`, whose comparison is the machine-word loop
    `verifyGo` since P18.4a, gives the answer of its body before P18.4a (`Nat.all` over checked reads,
    written out here), for every needle, every position and every `stop` up to the haystack's size.
    A `stop` past the haystack is not run: no caller passes one, and where the needle would cross the
    end both forms read `hay[i]!` out of bounds, a panic, which this driver counts as a failure.
    `verify_eq` (`LeangrepProofs`) covers those inputs: there `verify` still runs the old comparison. -/
    def verifyChecks : TestM Unit := do
      let old (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) : Bool :=
        let pat := rk.patterns[id]!
        pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!
      let needles : Array ByteArray := #[b "a", b "ab", b "aba", b "ba", b "b\x00", b "\x00", b "abab", b "xabay"]
      let some rk := RabinKarp.new needles | fail "automata-prefilter/verify/new" "no searcher"; return
      let mut comps := 0
      let mut yes := 0
      let mut atEnd := 0
      let mut diffs := 0
      for hay in [b "", b "a", b "ab", b "aba", b "abab", b "ababa", b "b", b "\x00", b "b\x00", b "ab\x00\x00a",
          b "xabay", b "aab", b "abaababab"] do
        for id in [0:needles.size] do
          for pos in [0:hay.size + 3] do
            for stop in [0:hay.size + 1] do
              let fast := rk.verify id hay pos stop
              comps := comps + 1
              if fast then yes := yes + 1
              if fast && pos + needles[id]!.size == hay.size then atEnd := atEnd + 1
              if fast != old rk id hay pos stop then
                diffs := diffs + 1
                if diffs ≤ 10 then
                  fail "automata-prefilter/verify" s!"needle {id} on {hay.data} at {pos}, stop {stop}: {fast}"
      IO.println s!"  [verify] {comps} comparisons ({yes} true, {atEnd} of them with the needle ending at the haystack's end)"
      checkEq "automata-prefilter/verify/differences" diffs 0
      check s!"automata-prefilter/verify/covers comparisons: {comps}, at least 3000" (comps ≥ 3000)
      check s!"automata-prefilter/verify/covers true: {yes}, at least 100" (yes ≥ 100)
      check s!"automata-prefilter/verify/covers the haystack's end: {atEnd}, at least 15" (atEnd ≥ 15)
    ```
- Step 2, the port, two edits in `Leangrep/AhoCorasick/Packed/RabinKarp.lean`.
  - Delete these eight lines and the empty line below them. They stand directly above the doc
    comment that starts `/-- A skip table for a needle set`; the lemma moves up, into the block
    of the next edit, because `verifyGo`'s termination proof needs it:
    ```lean
    /-- `i + 1` does not wrap below a bound (for the termination proofs below). -/
    private theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
      have hlt := USize.lt_iff_toNat_lt.mp hi
      have hsz := lim.toNat_lt_size
      rw [USize.toNat_add]
      have h1 : (1 : USize).toNat = 1 := by simp
      rw [h1]
      exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
    ```
  - Replace the four lines of `verify`, its doc comment and its definition,
    ```lean
    /-- `RabinKarp::verify`: is needle `id` a prefix of `hay[pos : stop]`? -/
    def verify (self : RabinKarp) (id : Nat) (hay : @& ByteArray) (pos stop : Nat) : Bool :=
      let pat := self.patterns[id]!
      pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!
    ```
    by this block (it compiled as printed; the first eight lines are the lemma just deleted):
    ```lean
    /-- `i + 1` does not wrap below a bound (for the termination proofs below). -/
    private theorem toNat_succ_of_lt (i lim : USize) (hi : i < lim) : (i + 1).toNat = i.toNat + 1 := by
      have hlt := USize.lt_iff_toNat_lt.mp hi
      have hsz := lim.toNat_lt_size
      rw [USize.toNat_add]
      have h1 : (1 : USize).toNat = 1 := by simp
      rw [h1]
      exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)

    /-- The loop of `verify`: is `hay[pos + i] = pat[i]` for every `i` from `j` on? The needle lies
    inside the haystack (`h`), so no read is checked, and the indices are machine words. -/
    def verifyGo (pat hay : @& ByteArray) (pos j : USize) (h : pos.toNat + pat.size ≤ hay.size) : Bool :=
      if hj : j < pat.usize then
        have hj' : j.toNat < pat.size :=
          Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) (by simpa [ByteArray.usize] using Nat.mod_le _ _)
        have hi : (pos + j).toNat < hay.size := by
          have : (pos + j).toNat ≤ pos.toNat + j.toNat := by rw [USize.toNat_add]; exact Nat.mod_le _ _
          omega
        if hay.uget (pos + j) hi == pat.uget j hj' then verifyGo pat hay pos (j + 1) h else false
      else true
    termination_by pat.usize.toNat - j.toNat
    decreasing_by
      have := toNat_succ_of_lt j pat.usize hj
      have := USize.lt_iff_toNat_lt.mp hj
      omega

    /-- `RabinKarp::verify`: is needle `id` a prefix of `hay[pos : stop]`? When that range lies inside
    the haystack, the comparison is `verifyGo`. The other branch is the function as it was before
    P18.4a: it runs only for a `stop` past the haystack, which no caller passes, or for a haystack of
    `USize.size` bytes or more, which cannot exist at run time. So the function is equal to its first
    form with no hypothesis (`verify_eq`, `LeangrepProofs`). -/
    def verify (self : RabinKarp) (id : Nat) (hay : @& ByteArray) (pos stop : Nat) : Bool :=
      let pat := self.patterns[id]!
      if h : pos + pat.size ≤ stop ∧ stop ≤ hay.size ∧ hay.usize.toNat = hay.size then
        verifyGo pat hay pos.toUSize 0 (by
          have : pos.toUSize.toNat ≤ pos := by simpa [Nat.toUSize] using Nat.mod_le _ _
          omega)
      else pos + pat.size ≤ stop && pat.size.all fun j _ => hay[pos + j]! == pat[j]!
    ```
  `lake build leangrep` passes, `lake test -- automata-prefilter` prints the same `[verify]`
  line and 82,346 passed, and `scripts/difftest.sh testdata/diff/needles.sh` 58 passed.
  `lake build` fails, in `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`: "unsolved goals" at
  `verify_iff` (its proof unfolds the old body), and the guards of the theorems below it no
  longer match. That is the failure to see first, and step 3 repairs it.
- Step 3, the proofs. In `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, replace the four
  lines of `verify_iff`, its statement and its proof,
  ```lean
  theorem verify_iff (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
      rk.verify id hay pos stop = true ↔ Occurs rk.patterns[id]! hay pos stop := by
    unfold RabinKarp.verify Occurs
    simp [nat_all_eq_true]
  ```
  by this block (it compiled as printed). The statement of `verify_iff` is unchanged (rule 1 of
  Phase 13); the three lines of its axiom guard, directly below, stay as they are. `lake build`
  passes, with the number of jobs it had before the task (441 on `main` with P18.2 and P18.3a:
  no new module):
  ```lean
  /-- The loop of `verify` (P18.4a) from `j` on: true exactly when every byte of the needle from `j` on
  is the haystack's. By induction on the bytes left; `hsz` (true of every array at run time) is what
  makes the machine-word index `pos + j` the number `pos.toNat + j.toNat`. -/
  theorem verifyGo_iff (pat hay : ByteArray) (pos : USize) (h : pos.toNat + pat.size ≤ hay.size)
      (hsz : hay.size < USize.size) : ∀ (n : Nat) (j : USize), pat.size - j.toNat = n →
        (verifyGo pat hay pos j h = true ↔
          ∀ i, j.toNat ≤ i → i < pat.size → hay[pos.toNat + i]! = pat[i]!) := by
    have hus : pat.usize.toNat = pat.size := by
      simp [ByteArray.usize, Nat.toUSize, Nat.mod_eq_of_lt (show pat.size < USize.size by omega)]
    intro n
    induction n with
    | zero =>
      intro j hn
      rw [verifyGo]
      have hj : ¬ j < pat.usize := by rw [USize.lt_iff_toNat_lt, hus]; omega
      simp only [hj, dite_false, true_iff]
      intro i h1 h2
      omega
    | succ n ih =>
      intro j hn
      rw [verifyGo]
      have hjn : j.toNat < pat.size := by omega
      have hj : j < pat.usize := by rw [USize.lt_iff_toNat_lt, hus]; exact hjn
      have hadd : (pos + j).toNat = pos.toNat + j.toNat := by
        rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)
      have hsucc : (j + 1).toNat = j.toNat + 1 := toNat_succ_of_lt j pat.usize hj
      simp only [hj, dite_true, uget_eq, hadd]
      by_cases hb : hay[pos.toNat + j.toNat]! = pat[j.toNat]!
      · simp only [hb, beq_self_eq_true, ite_true]
        rw [ih (j + 1) (by omega), hsucc]
        constructor
        · intro hall i h1 h2
          by_cases hij : i = j.toNat
          · subst hij; exact hb
          · exact hall i (by omega) h2
        · intro hall i h1 h2
          exact hall i (by omega) h2
      · have hne : (hay[pos.toNat + j.toNat]! == pat[j.toNat]!) = false := by simpa using hb
        simp only [hne, Bool.false_eq_true, ite_false, false_iff]
        intro hall
        exact hb (hall j.toNat (Nat.le_refl _) hjn)

  /-- info: 'Leangrep.AhoCorasick.Packed.verifyGo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms verifyGo_iff

  /-- `verify` is the function it was before P18.4a: its body with the comparison written as
  `Nat.all` over checked reads. No hypothesis: outside the loop's domain the function still is that
  body. -/
  theorem verify_eq (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
      rk.verify id hay pos stop =
        (pos + rk.patterns[id]!.size ≤ stop &&
          rk.patterns[id]!.size.all fun j _ => hay[pos + j]! == rk.patterns[id]![j]!) := by
    unfold RabinKarp.verify
    dsimp only
    split
    · rename_i h
      obtain ⟨hle, hstop, hu⟩ := h
      have hsz : hay.size < USize.size := by rw [← hu]; exact hay.usize.toNat_lt_size
      have hpos : pos.toUSize.toNat = pos := by
        simp [Nat.toUSize, Nat.mod_eq_of_lt (show pos < USize.size by omega)]
      rw [Bool.eq_iff_iff, verifyGo_iff _ hay pos.toUSize (by omega) hsz _ 0 rfl, Bool.and_eq_true,
        decide_eq_true_eq, nat_all_eq_true]
      simp only [hpos, beq_iff_eq, hle, true_and]
      constructor
      · intro hall i hi; exact hall i (by simp) hi
      · intro hall i _ hi; exact hall i hi
    · rfl

  /-- info: 'Leangrep.AhoCorasick.Packed.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs in
  #print axioms verify_eq

  theorem verify_iff (rk : RabinKarp) (id : Nat) (hay : ByteArray) (pos stop : Nat) :
      rk.verify id hay pos stop = true ↔ Occurs rk.patterns[id]! hay pos stop := by
    rw [verify_eq]
    unfold Occurs
    simp [nat_all_eq_true]
  ```
- The module headers (comments). In `Leangrep/AhoCorasick/Packed/RabinKarp.lean`, add this
  bullet as the last of "Deliberate differences from Rust:", directly above the header's closing
  `-/`:
  ```
  - `verify` compares through `verifyGo` (P18.4a): a loop over machine-word indices whose reads are
    not checked, since the needle is known to lie inside the haystack. Rust's `Pattern::is_prefix`
    compares the two slices four bytes at a time. The port's first form (`Nat.all` over checked
    reads) is kept as the branch for a `stop` past the haystack, so `verify` is that form on every
    input (`verify_eq`, `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`).
  ```
  In `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, add this bullet to the header's list,
  directly above the line that starts ``* `hashRange_congr`: the hash of a window``:
  ```
  * `verifyGo_iff`, `verify_eq` (P18.4a): the machine-word loop that `verify` runs since P18.4a is true
    exactly when every byte of the needle is the haystack's, and `verify` is the function it was before,
    on every input. `verify_iff` is proved from `verify_eq`; its statement is P13.2's.
  ```
- The four commands. Session 223 saw, on the tree with P18.2 and P18.3a: `lake build` "Build
  completed successfully (441 jobs)" (the known `hj` warning in RabinKarp, now at line 231);
  `lake test` 74 summary lines that sum to 732,441 passed, 0 failed,
  25,968 skipped (four more than before: `automata-prefilter` 82,346);
  `scripts/difftest.sh` `difftest-selftest: 26 passed, 0 failed` and `difftest: 2864 passed, 0
  failed` (26 more than before: `needles.sh`); `scripts/lint.sh` `lint: ok`. The binary is
  `022f51a8cc1fd16a` (from the base `43538b2d89d10579`). The revised task adds four suite passes and 27
  differential cases over its actual base (2,865 differential passes on the session 223 base).
- The gate. Target case: `one_needles_long`. Controls: `one_needles_dense`, `one_alternate`,
  `one_alternate_casei`, `one_literal_casei` (the skip scan), `walk_ignore_suffix` (globset's
  suffix strategy calls `verify`), `one_words_100` (the rolling scan calls it on a hash hit).
  Session 223 saw (base `43538b2d89d10579`, new `022f51a8cc1fd16a`):

  | case | base | new | change |
  |---|---:|---:|---:|
  | tree_files_pipe | 17 | 18 | +5.9% |
  | tree_unicode_greek | 75 | 72 | -4.0% |
  | one_literal_casei | 20 | 20 | +0.0% |
  | one_alternate | 23 | 23 | +0.0% |
  | one_only_matching | 41 | 39 | -4.9% |
  | ml_dense_1m | 32 | 34 | +6.2% |
  | one_miss | 10 | 11 | +10.0% |
  | one_alternate_casei | 46 | 44 | -4.3% |
  | one_needles_dense | 53 | 53 | +0.0% |
  | one_needles_long | 93 | 65 | -30.1% |
  | walk_many_roots | 20 | 19 | -5.0% |
  | walk_ignore_suffix | 20 | 20 | +0.0% |
  | compile_words_100 | 8 | 8 | +0.0% |
  | one_words_100 | 159 | 151 | -5.0% |

- Done when: `verifyGo_iff`, `verify_eq` and `verify_iff` are proved as printed, each with its
  guard (`verify_iff`'s is the one that was there); `verify` calls `verifyGo`; `lake test --
  automata-prefilter` prints the `[verify]` line and four passes more than before;
  `scripts/difftest.sh testdata/diff/needles.sh` prints 58 passed; the four commands pass; the
  gate holds; both header bullets are there; PROGRESS.md has both gate tables, and its note
  "Several needles" says that `verify` is a loop over machine words since P18.4a
  (`one_needles_long` with its two times), that what is left of that case is the number of
  candidates, and that sets of more than 64 needles now have differential cases and still run
  the rolling scan (PLAN.md P18.4, "The brief's second item is not planned"). TESTING.md section
  4, the paragraph "Current files": the entry of `needles.sh` gains "; 58 at P18.4a, with sets
  of 70, 71 and 130 needles". PORT_MAP.md: add `P18.4a` to the
  task column of the row of `aho-corasick-1.1.4/src/packed/rabinkarp.rs` and to its notes
  "`verify` compares in a loop over machine words (`verifyGo`), proved equal to its first form
  (`verify_eq`: P18.4a)". PLAN.md "The library" (Phase 13): the line of
  `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean` gains `, P18.4a`.

### P18.4b `[x]` The step's table, and the merge (rules 5 and 6): not merged
- Depends on: P18.4a, `[x]` or dropped by rule 4 (in the worktree's PLAN.md).
- Step 1. Run the rule 6 paired timing protocol in the active step worktree using
  `.lake/p18.4/base` and the final candidate. Save both tables and all raw logs.
- Step 2. Merge if at least one target (`one_needles_long`) passes rule 4
  and all cases pass rule 3. If all port tasks were dropped, record “not merged.”

- Step 3, the records, in the worktree, committed to `p18.4`: mark this task `[x]`; a
  PROGRESS.md entry with the whole table, its two lines of geometric means, each run's `uptime`,
  both sha256 and the decision with its reason; in "Performance notes", one line under "Phase 18,
  the starting point" with the two geometric means after the step. Show the user the whole
  table in the session's last message.
- Step 4a, if the decision is to merge: in the main checkout (the only commands of the step that
  run there, with step 4b's), `git merge --no-ff p18.4`. A conflict in PLAN.md, PROGRESS.md or
  DECISIONS.md (a session on `main` planned another step meanwhile) is resolved by keeping both
  sides, PROGRESS.md's entries in merge order with the later ones renumbered. Then, in the main
  checkout, the four commands (the numbers of P18.4a) and `sha256sum .lake/build/bin/leangrep`
  (the sha256 of the worktree's binary). Do not push. The worktree and the branch stay.
- Step 4b, if not: nothing of the port is merged and the branch `p18.4` is kept. In the main
  checkout, mark P18.4a and P18.4b `[x]` with the words "not merged" added to each title, add a
  PROGRESS.md entry with the table and the reason (copied from the branch's entry), and commit
  those two files to `main`.
- Done when: PROGRESS.md on `main` has the 54-row table with both lines of geometric means and
  the decision; on a merge, `git log --oneline -1 main` is the merge commit, the four commands
  pass in the main checkout and `git status --porcelain` there is empty; the user has seen the
  table.

### P18.4c `[ ]` P18.4a re-timed under A-35, and the merge (rules 3 to 6 as amended)

- Depends on: P18.1b (`[x]`: its null test passed), DECISIONS.md A-35. P18.4a's candidate is
  preserved at `69f7908` on the branch `p18.4` (binary `022f51a8cc1fd16a`); `main`'s binary is still
  its base `43538b2d89d10579` (no port change since `9be81fa`). P18.4a's and P18.4b's titles keep
  "not merged": the record of the protocol they ran under.
- The worktree, from the main checkout, as "The step's worktree" above with the branch and path of
  this task (`p18.4c`, `../leangrep-p18.4c`, or the session tool's own): link `reference`, copy
  `.lake`, `mkdir -p .lake/p18.4`, `lake build` there (nothing rebuilt; the sha256 is `main`'s),
  save that binary as `.lake/p18.4/base`. Then apply P18.4a's candidate, its files and nothing else
  (not its PROGRESS.md: that entry is history on its own branch):
  `git -C <the p18.4 worktree> diff 9be81fa 69f7908 -- Leangrep/AhoCorasick/Packed/RabinKarp.lean
  LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean Tests/AutomataPrefilter.lean
  testdata/diff/needles.sh TESTING.md > <evidence>/p18.4a.patch`, then in the new worktree
  `git apply --check <evidence>/p18.4a.patch` and `git apply <evidence>/p18.4a.patch`.
- `lake build`: the binary's sha256 is the candidate's, `022f51a8cc1fd16a...` (if not, compare the
  diff with `69f7908` and stop). The four commands: 441 jobs; 74 summary lines, 732,441 passed, 0
  failed, 25,968 skipped; `difftest-selftest: 26 passed, 0 failed`, `difftest: 2865 passed, 0
  failed`; `lint: ok`; the guards of `verifyGo_iff`, `verify_eq` and `verify_iff` print
  `[propext, Classical.choice, Quot.sound]`.
- The gate. P18.4 has one port task, so its task gate and its merge gate compare the same pair
  (`main`'s binary and this candidate): one gate decides both. A = `.lake/p18.4/base`, B = the
  candidate; target `one_needles_long`; the protocol of "Paired timing" since A-35, with its one
  confirmation schedule if only cases other than the target regress.
- If the gate passes: in the worktree, commit the candidate's files, this task's `[x]`, a
  PROGRESS.md entry (the gate's tables pooled and by pair for both suites, the confirmation schedule
  if one ran, every `uptime`, both sha256 and the decision; and the note "Several needles" as
  P18.4a's done-when gives it), PORT_MAP.md's row of `aho-corasick-1.1.4/src/packed/rabinkarp.rs`
  (task column `P18.4a, P18.4c`, and the note P18.4a's done-when gives), and PLAN.md "The library"
  (the line of `LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean` gains `, P18.4a`). Then, in the
  main checkout, `git merge --no-ff` of this branch (a conflict in PLAN.md, PROGRESS.md or
  DECISIONS.md: keep both sides), the four commands there with the numbers above, and `sha256sum
  .lake/build/bin/leangrep` = `022f51a8cc1fd16a...`. Do not push.
- If it fails: nothing is merged. In the main checkout, this task `[x]` with "not merged" added to
  its title and a PROGRESS.md entry with the tables and the reason, committed to `main`. The
  branches stay.
- Done when: PROGRESS.md on `main` has the gate's tables (pooled, both suites) and the decision; on
  a merge, `git log --oneline -1 main` is the merge commit, the four commands pass in the main
  checkout with the numbers above, its binary is `022f51a8cc1fd16a...` and `git status --porcelain`
  there is empty.

#### Follow-up proof and optimization candidates

DECISIONS.md PR-24 gives the interval-skip, line-count, line-start and cache-decoding
statements and their negative controls. It also specifies reachable verifier bounds and
loop progress. These are proposals for selection after the measurements. P18.2d's clamped
suffix equality and P18.4a's unconditional verifier equality remain the rewrite contracts.

### P18.5 Regex compile: `ByteSet` and the UTF-8 sequences (a step: not planned yet)

Brief for the planning session (PR-20 candidate 4).

- **What.** The start-up cost of a pattern that repeats a Unicode class. Best of five, ms, on an
  empty file (rg, leangrep): `\w` 6.9, 9.7; `\w{5}` 4.7, 20.6; `\w{25}` 10.2, 56.7; `\pL{25}` 8.9,
  51.2; `\d{25}` 6.1, 15.8. `start_unicode` is 59 ms against 11, and the same cost is inside
  `one_no_literal` (105 ms), `tree_no_literal` (132) and `one_unicode_boundary`.
- **`ByteSet.bits` is one 256-bit `Nat`** (`Leangrep/RegexAutomata/Util/Alphabet.lean`), a GMP
  number; Rust's is `BitSet([u128; 2])` (`regex-automata/src/util/alphabet.rs:749`).
  `ByteClassSet.setRange` is 26.5% inclusive of `start_unicode` (283 samples, 5 runs; session 128
  had 25.8% of 1,080). The big-number work is this function's: 68 of the 283 samples are in or
  under GMP and Lean's `Nat` big-number functions (`lean_nat_shiftl`, `lean_nat_big_lor`,
  `__gmpz_*`, with the `malloc` and `free` they call), and 67 of the 68 are under `setRange`
  (`jeprof --text --cum --focus='gmp|lean_nat_big|lean_nat_shiftl'` on the five profiles). Fixed
  words with a lemma that each operation is the `Nat` one moves toward Rust.
- **`Utf8Sequences.toArray`** is 18.4% inclusive (17.0% of 1,763 samples in session 159). PR-15
  named the change: a generator that builds no intermediate lists, proved equal to `toArray`. It
  must return the same array in the same order (the forward compiler reads the order:
  `classSequences_ordered`); P13.41 to P13.44 are its theorems (`LeangrepProofs/RegexSyntax/Utf8.lean`).
- **Not in this brief, for the plan to weigh.** The class is compiled once per copy (`\w{25}` is
  25 compilations, in Rust too); `cUnicodeClassReverseWithSuffix` is 24.0% inclusive; the
  allocator is about 40% flat. `compile_words_10k` (6.7x) is another path:
  `LiteralTrie.compile` 29.2% inclusive of 506 samples.
- **Target cases.** `start_unicode`, `start_unicode_casei`, `one_no_literal`, `tree_no_literal`;
  controls `start_literal`, `compile_words_*`, `tree_unicode_greek`. Suites `automata-nfa`
  (`nfa.jsonl` records each NFA state by state, so any change of the compiled NFA shows) and
  `syntax-utf8`.

### P18.6 Aho-Corasick (a step: not planned yet; the last of the round)

Brief for the planning session (PR-20 candidate 3, the user's choice: A-29; D-013 as amended).

- **What rg uses it for** (read in session 220). `Choice::new` tries it as a prefilter after
  Memmem, Teddy and the byte set (`regex-automata/src/util/prefilter/mod.rs:623`): leftmost-first,
  `StartKind::Both`, no prefilter of its own, the DFA up to 500 needles and the contiguous NFA
  above (`util/prefilter/aho_corasick.rs`). `Pre::from_alternation_literals`
  (`meta/strategy.rs:314`) makes it the whole strategy for a plain alternation of 3,000 literals
  or more (`meta/literal.rs:76`). The port skips both today (PORT_MAP.md).
- **Size** (`wc -l`, comments and tests included): `nfa/noncontiguous.rs` 1,762 (every automaton
  is built from it), `dfa.rs` 835, `nfa/contiguous.rs` 1,141, `automaton.rs` 1,608, `tests.rs`
  1,664. Which automata to port is the plan's first decision: the 10,000-word case runs on the
  contiguous NFA in rg, whose packed layout is the hardest of the three to prove.
- **Three parts, as P13.6 to P13.8** (rule 1, rule 5): the port with the crate's tests, not used;
  the theorem that its search is the leftmost-first occurrence, against `IsLeftmostFirst`
  (`LeangrepProofs/AhoCorasick/Packed/RabinKarp.lean`, the specification `findAt_spec` is stated
  with); then the switch with its gate. Only the third part can be faster, so all three are
  merged or none.
- **Evidence.** `one_words_10k`: 388 ms against rg's 53, on the lazy DFA, 379 samples with the
  allocator and determinization on top (`scanFwdFast` 10.6%). `one_words_100` and `one_words_1k`
  as P18.4 leaves them.
- **From P18.4's plan (session 223; DECISIONS.md PR-23 item 1, Q-34).** rg's Teddy takes at most
  64 needles (`packed/teddy/builder.rs:113`); above them `Choice::new` builds Aho-Corasick. The
  port's sets of 65 to 250 exact literals are `meta`'s `Pre` on the rolling scan (101 words: 157
  ms; rg 31), and P18.4 left them there. With no prefilter at all the lazy DFA searches those 101
  words in 57 ms, but the pattern is then `Core`: 2 ms of start-up, a difference from rg under
  `--regex-size-limit` (D-026), and the same list under `-w` four times slower. Those are the
  numbers an Aho-Corasick prefilter has to beat, and the three costs it must not have.
- **Target cases.** `one_words_10k`, `one_words_1k`, `one_words_100`; controls `compile_words_*`
  (building the automaton is start-up cost), `one_alternate`, `one_needles_dense`.
- **Rust.** Toward Rust: it ports what D-013 skipped.

# PLAN

Port of ripgrep 15.2.0 to Lean 4. Read CLAUDE.md first; DECISIONS.md binds this plan.

Contents: [how to use](#how-to-use-this-file) · [survey](#survey) ·
[phases](#phases) · tasks for phases [1](#phase-1-foundations) [2](#phase-2-regex-syntax)
[3](#phase-3-regex-engine) [4](#phase-4-matcher) [5](#phase-5-searcher) [6](#phase-6-printer)
[7](#phase-7-globset) [8](#phase-8-ignore-and-walker) [9](#phase-9-cli)
[10](#phase-10-ripgreps-integration-tests) [10R](#phase-10r-fixes-from-the-review) [11](#phase-11-later-tier)
[12](#phase-12-performance) [13](#phase-13-proofs)

## How to use this file

- A task is one session's work: implement it **and** make its tests pass.
- Status markers: `[ ]` not started, `[~]` in progress, `[x]` done. Only the session that makes
  the "done when" line true may write `[x]`.
- **Next task** = the first `[ ]` or `[~]` task, in file order, whose dependencies are all `[x]`.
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
| 11 | Later-tier features | 16 | 18 to 24 |
| 12 | Performance | open | 10 or more |
| 13 | Proofs | not planned | - |

Dependencies between phases: 1 → 2 → 3 → 4 → 5 → 6; 7 needs 3; 8 needs 7; 9 needs 6 and 8;
10 needs 9. Phase 7 and 8 tasks may be done before Phase 5 and 6 if a session is blocked.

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

### P3.6b Compiler A, reverse: moved to P11.16
- The user's answer A-9 (DECISIONS.md): the three reverse tests stay as skipped tests in
  `automata-nfa` (3 skips allowed there until P11.16), and the reverse compiler path is ported
  after the first usable version. See P11.16.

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
  `from_iter`) already pass in suite `walk`. P11.9 is left with the CLI flags.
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
  Stubs rows, P11.2 to P11.5 and P11.7 to P11.12). The other 13 belong to skip-tier flags,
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
- **P11.4b `[ ]` Printer options B.** `--max-columns-preview` with grapheme segmentation.
  At least 5 cases with the flag, `defs.rs`'s `test_max_columns_preview`, the rgtests
  `f1078_max_columns_preview1`, `f1078_max_columns_preview2`, `f917_trim_max_columns_matches`,
  and in `printer-standard`: `max_columns_preview`, `max_columns_with_count_preview_no_match`,
  `max_columns_with_count_preview_one_match`, `max_columns_with_count_preview_two_matches`,
  `only_matching_max_columns_preview`. Depends on: P11.4a, and the user's answer to Q-12.
- **P11.5 `[ ]` Search options.** `--crlf`, `--null-data`, `--passthru`,
  `--stop-on-nonmatch`, `--count-matches`, `--include-zero`, `--no-unicode`,
  `--regex-size-limit`, `--dfa-size-limit`. At least 35 cases, among them rgtest
  `stop_on_nonmatch` (`tests/feature.rs`), the only Rust test of the option:
  `stopOnNonmatch` in `Searcher/Core.lean` was ported in P5.3 and has no test until then
  (P10R.8). Depends on: P9.5.
- **P11.6 `[ ]` Multi-line A: searcher.** The `MultiLine` strategy. Done when the multi-line
  tests of `searcher/glue.rs` pass in `lake test -- searcher`, and `searcher-glue` reports
  0 skipped (today 287: the three multi-line tests and the 284 `multiline-*` configurations
  that P5.7 names). Depends on: P9.5.
- **P11.7 `[ ]` Multi-line B: printer and flags.** `-U`, `--multiline-dotall`; the
  `*_multi_line*` tests of `standard.rs`; `tests/multiline.rs` (8 cases). Depends on: P11.6.
- **P11.8 `[ ]` JSON and stats.** `crates/printer/src/json.rs`, `jsont.rs`, `stats.rs`;
  `--json`, `--stats`; `tests/json.rs` (9 cases). The output contains elapsed times, so this
  task also adds a normalising comparison to `scripts/difftest.sh`. Depends on: P9.5.
- **P11.9 `[ ]` Walker options.** `-L` with loop detection (D-014), `--max-filesize` with
  `crates/cli/src/human.rs`, `--sort`, `--sortr`, `--sort-files`, skipping our own stdout.
  Plus the four `walk.rs` tests left by P8.5. Depends on: P9.5.
- **P11.10 `[ ]` Filter options.** `--iglob`, `--glob-case-insensitive`, `--type-add`,
  `--type-clear`, `--type-list`, `--ignore-file`, `--ignore-file-case-insensitive`,
  `--no-ignore-files`, `--no-ignore-global`, `--no-ignore-exclude`, `--no-require-git`.
  Depends on: P9.5.
- **P11.11 `[ ]` Input and configuration.** `-f` with `crates/cli/src/pattern.rs`; the
  configuration file (`crates/core/flags/config.rs`, `--no-config`); `--no-messages`,
  `--no-ignore-messages`, `--line-buffered`, `--block-buffered`. Depends on: P9.5.
- **P11.12 `[ ]` Diagnostics.** `--debug`, `--trace` (`crates/core/logger.rs`), suggestions
  for unrecognised flags (`parse.rs`). Depends on: P9.5.
- **P11.13 `[ ]` Sweep.** Port every remaining `rgtest!` whose flags are now supported; bring
  TESTING.md's table to "ported" or "not applicable, reason" for all 333. Depends on: P11.1
  to P11.12.
- **P11.14 `[ ]` UTF-16 BOM transcoding.** rg transcodes a file that starts with a UTF-16LE or
  UTF-16BE BOM to UTF-8 before searching (`crates/searcher/src/searcher/mod.rs`:
  `slice_needs_transcoding` and the decoder set up in `SearcherBuilder::build`). Add a UTF-16
  to UTF-8 decoder in front of the reader. `--encoding` stays out of scope. Done when
  `later-utf16.sh` prints `0 failed` with at least 10 cases: both byte orders, an unpaired
  surrogate, an odd byte count, a match on the first line, and a UTF-16 file without a BOM
  (which must still be treated as binary). Depends on: P9.5.
- **P11.15 `[ ]` File names that are not valid UTF-8.** Blocked: Lean's `readDir` cannot
  return such names (D-008). It needs a standard-library API that exposes raw bytes, or a
  small FFI shim outside the pure core, which is a change to the FFI policy. Before starting,
  write the proposal in DECISIONS.md and get the user's answer. Depends on: P9.5 and that
  answer.
- **P11.16 `[ ]` Reverse Thompson compiler (was P3.6b; A-9).** The reverse, non-shrinking
  compiler path of `compiler.rs`: the `reverse` option, reversed concatenation and looks,
  `UnsupportedCaptures`, `c_unicode_class_reverse_with_suffix`, and `Utf8SuffixMap` of
  `map.rs` (about 130 lines; `range_trie.rs`, the shrinking path, stays skipped). Done when
  `lake test -- automata-nfa` passes with 0 failed and 0 skipped, with
  `compile_non_binary_union`, `compile_yes_reverse_unanchored_prefix_with_start_anchor` and
  `compile_no_reverse_unanchored_prefix_with_end_anchor` ported in place of the skip in
  `reverseSkipped`. Depends on: P9.5.

---

## Phase 12: performance

Not planned in detail, and not before Phase 10 is done. Until then, performance problems are
only noted in PROGRESS.md.

- **P12.1 `[ ]` Measure.** A benchmark script comparing wall time with rg on a fixed corpus
  (for example `reference/`), and a profile. Record the baseline in PROGRESS.md and write the
  following tasks from what the profile shows.
- Candidates, in the order they are expected to pay off:
  1. Literal extraction and prefilters: `regex-syntax/src/hir/literal.rs`,
     `regex-automata/src/util/prefilter/`, and `crates/regex/src/literal.rs` (skip lines that
     cannot match).
  2. `memmem` with Two-Way; then `@[extern]` for `Leangrep/Memchr.lean` under the FFI policy.
  3. The bounded backtracker for short haystacks.
  4. globset's literal, extension, prefix and suffix strategies.
  5. A lazy DFA.
- Not for speed, but it needs the same pieces: rg's match bounds (D-022). Matching them means
  porting `meta`'s `ReverseSuffix` strategy: the suffix literals of candidate 1 with the
  prefilter's `is_fast` verdict, a reverse search on P11.16's reverse NFA, and Rust's
  fallback conditions (`meta/limited.rs`, a lazy DFA that gives up). Building that reverse
  NFA under the size limit also removes the `\pL{2448}` divergence (D-006). When either is
  done, remove its row from TESTING.md "Known divergences" and add the row's command to a
  case file.
- Every such task keeps all suites passing and adds a differential test between the fast path
  and the path it replaces.

## Phase 13: proofs

Not planned. The pure core (D-005) is kept free of IO, `opaque`, `@[implemented_by]` and
`unsafe` so that this phase stays possible. Mathlib and CsLib are not used by the port, but
this is the phase where they could help, in a separate proof library (D-020). Likely first targets: interval sets, UTF-8
sequences, the glob translator, gitignore matching.

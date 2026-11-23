# PORT_MAP

Every relevant Rust source file, the Lean module it is ported to, and its status. Update the
status column at the end of every session (CLAUDE.md rule 9).

- **Status** is one of `not started`, `in progress`, `done`, `skipped`. A file is `done` only
  when every task in its Task column is `[x]` in PLAN.md.
- **Skipped** rows give the reason. "out of scope" refers to DECISIONS.md part 1; D-nnn to a
  planning decision there.
- **Code lines** are non-blank, non-comment Rust lines without unit-test modules, measured at
  planning time. A directory row sums its files. The rows session 80 added by splitting a
  directory row (`dfa/`, bstr's `unicode/`) were counted by a small script; its sums come out
  a few percent below the directory rows they replace (`dfa/`: 7,242 against 7,784).
- **Task** `P12.n` is a task of the performance phase (PLAN.md Phase 12, planned by P12.1 in
  session 118). A row lists the P12 tasks that port parts of its file not ported yet, and is
  `in progress` until they are done; a P12 task that only makes ported code faster (P12.2,
  P12.3) is named in the row's notes and leaves its status alone.
- **Task** `P17.n` is a task of the lazy DFA phase (PLAN.md Phase 17, planned in session 149).
  The `hybrid/` directory row became one row per file; the `meta` rows that P17.5 extends are
  `in progress` until it is done. P17.6a and P17.6b (PR-12, accepted as A-22) thread the
  matcher's cache: the `Matcher`, grep-regex, searcher, printer and `core/search.rs` rows
  name them and are `in progress` until they are done.
- A Lean path here is the planned location. If a session needs a different split, it logs the
  reason in PROGRESS.md and updates this file (CLAUDE.md rule 5).

Reference versions: ripgrep 15.2.0 and the crate versions in DECISIONS.md D-002.

## memchr 2.8.3

Rust paths are relative to `reference/memchr-2.8.3/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `memchr.rs` | 440 | `Leangrep/Memchr.lean` | P1.1, P12.7 | done | Takes `(hay, start, stop)`, returns absolute offsets, clamps bounds. P12.7: first-order `USize` loops (`uget`). |
| `arch/all/memchr.rs` | 474 | `Leangrep/Memchr.lean` | P1.1 | done | Portable fallbacks; the algorithms to follow. |
| `memmem/` | 957 | `Leangrep/Memchr.lean` | P1.1, P12.7 | done | `find`, `rfind`, `Finder`, `FinderRev`, the portable `Searcher`/`SearcherRev` selection (empty, one byte, Two-Way with the fallback `Prefilter` and `PrefilterState`). The naive search of P1.1 stays as `findNaive`/`rfindNaive`, the test oracle. No iterators, builder or `PrefilterConfig` (session 127). |
| `arch/all/twoway.rs` | 421 | `Leangrep/Memchr.lean` | P12.7 | done | `TwoWay.forward`/`reverse` (`Finder::new`, `FinderRev::new`), the small and large searches, `Suffix`, `Shift`, `ApproximateByteSet`; its five tests in suite `memchr` (session 127). |
| `arch/all/rabinkarp.rs` | 209 | - | - | skipped | Performance only: Rust uses it under 64 (or 16) bytes of haystack for its quicker setup; same answers as Two-Way, which the port always uses (P12.7, module header). |
| `arch/all/shiftor.rs` | 41 | - | - | skipped | Performance only. |
| `arch/all/packedpair/` | 398 | `Leangrep/Memchr.lean` | P12.7 | done | The scalar pair finder (`Pair.new`, `Prefilter.find`); not SIMD. `default_rank.rs` is regex-syntax's identical `BYTE_FREQUENCIES` (`RegexSyntax/Rank.lean`). |
| `arch/all/mod.rs` | 61 | - | - | skipped | Small helpers; `is_suffix` and `is_prefix` are inlined in `Shift.forward`/`reverse` (`forwardPeriodic`, `reversePeriodic`). |
| `arch/x86_64/` | 1,412 | - | - | skipped | SIMD (out of scope). |
| `arch/aarch64/` | 596 | - | - | skipped | SIMD (out of scope). |
| `arch/wasm32/` | 573 | - | - | skipped | SIMD (out of scope). |
| `arch/generic/` | 873 | - | - | skipped | SIMD (out of scope). |
| `arch/mod.rs` | 13 | - | - | skipped | Module glue. |
| `vector.rs` | 289 | - | - | skipped | SIMD (out of scope). |
| `cow.rs` | 79 | - | - | skipped | Rust ownership plumbing. |
| `ext.rs` | 31 | - | - | skipped | Rust pointer helpers. |
| `lib.rs` | 170 | - | - | skipped | Module glue. |
| `macros.rs` | 15 | - | - | skipped | Rust macros. |
| `tests/` | 983 | `Tests/` | P1.1 | not started | Source of edge cases; property tests are written fresh. |

## bstr 1.13.0

Rust paths are relative to `reference/bstr-1.13.0/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `utf8.rs` | 777 | `Leangrep/Bstr/Utf8.lean` | P1.2 | done | `validate` is Rust's `slow` path; `Utf8Chunks` not ported. |
| `ext_slice.rs` | 1,094 | `Leangrep/Bstr/ByteSlice.lean` | P1.2 | done | Only the functions ripgrep calls (listed in P1.2), plus `find_iter`. Return copies, not sub-slices. |
| `escape_bytes.rs` | 322 | `Leangrep/Bstr/Escape.lean` | P1.2 | done | Whole-result loops instead of char-at-a-time state machines. |
| `ext_vec.rs` | 417 | - | - | skipped | `push_str` and friends are `ByteArray` appends in Lean. |
| `ascii.rs` | 181 | - | - | skipped | ASCII fast paths; performance only. |
| `byteset/` | 352 | - | - | skipped | Performance only. |
| `unicode/grapheme.rs` | 143 | `Leangrep/Bstr/Unicode/Grapheme.lean` | P15.5 | done | Forward only: `decode_grapheme` and `GraphemeIndices::next`, behind `grapheme_indices` of `ext_slice.rs`, which the printer calls for `--max-columns-preview` (the row used to say ripgrep does not use it). Not planned: `decode_last_grapheme`, `Graphemes`. |
| `unicode/fsm/grapheme_break_fwd.rs` and its `.littleendian.dfa` | 12 | `Leangrep/Bstr/Unicode/Fsm/GraphemeBreakFwd.lean` and a hex text file | P15.5 | done | A 22,420-byte sparse DFA in regex-automata's wire format, embedded as hex text (D-007) and read by `RegexAutomata/Dfa/Sparse.lean` (D-024). |
| `unicode/` (the rest) | 566 | - | - | skipped | Word and sentence segmentation and the other seven DFAs; ripgrep does not use them. `whitespace.rs` (used by `trim`) is reimplemented in `ByteSlice.lean` by decoding and testing `White_Space`. Copies of some DFA files are test data (`testdata/dfa/`, P15.3, P16.4). |
| `io.rs` | 231 | - | - | skipped | Line reading over `io::BufRead`; the searcher has its own. `-f` (P11.11a, `for_byte_line`) and the configuration file (P11.11b, `for_byte_line_with_terminator`) read the whole input and split it with `ByteSlice.lines` and `linesWithTerminator`, which give the same lines (D-027). |
| `bstr.rs` | 40 | - | - | skipped | Rust type plumbing. |
| `bstring.rs` | 49 | - | - | skipped | Rust type plumbing. |
| `impls.rs` | 1,151 | - | - | skipped | Rust trait impls. |
| `lib.rs` | 383 | - | - | skipped | Module glue. |
| `tests.rs` | 24 | `Tests/Bstr.lean` | P1.2 | done | `LOSSY_TESTS`, copied into the test suite. |

## regex-syntax 0.8.11

Rust paths are relative to `reference/regex-syntax-0.8.11/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `ast/mod.rs` | 1,119 | `Leangrep/RegexSyntax/Ast.lean` | P1.3 | done | All types and methods; `Drop` and `arbitrary` not ported. |
| `ast/parse.rs` | 1,727 | `Leangrep/RegexSyntax/Ast/Parse.lean` | P2.2 to P2.5 | done | P2.2: state, primitives, escapes, groups, flags, `x`-mode spacing and comments, nest limit. P2.3: repetition, `parse_decimal`. P2.4: Perl, Unicode, ASCII and bracketed classes, the class stack, `peek`, `peek_space`. P2.5: no code change; `x`-mode records turned on and `x`-mode class and repetition patterns added to the corpus. Every golden record agrees, none skipped. `is_meta_character` and `is_escapeable_character` of `lib.rs` live here. P12.9: `isAlphabetic`/`isAlphanumeric` take the standard library's ASCII path, so startup decodes no table. |
| `ast/print.rs` | 345 | `Leangrep/RegexSyntax/Ast/Print.lean` | P2.2 | done | Direct recursion in the visitor's order; `Printer`/`PrinterBuilder` have no options and are not ported. Class and repetition printing are checked (`print_repetition`, `print_class`). |
| `ast/visitor.rs` | 361 | - | - | skipped | Heap-based traversal to avoid stack overflow in Rust. Lean code recurses; the nest limit bounds depth. |
| `hir/mod.rs` | 1,523 | `Leangrep/RegexSyntax/Hir.lean` | P1.3, P2.6, P2.7, P2.9, P2.10 | done | Types, `Look`, `LookSet` done (P1.3); class operations done (P2.6); Unicode case folding of classes done, in `Unicode.lean` because it needs `SimpleCaseFolder` (P2.7); `try_case_fold_simple` not ported (cannot fail here); smart constructors with their helpers and the `Properties` constructors done (P2.9), and checked property by property against golden data (P2.10). |
| `hir/interval.rs` | 361 | `Leangrep/RegexSyntax/Hir/Interval.lean` | P2.6 | done | Set operations return new sets; the per-range fold function is an argument of `caseFoldSimple`; no `CaseFoldError` (folding cannot fail here). |
| `hir/translate.rs` | 1,042 | `Leangrep/RegexSyntax/Hir/Translate.lean` | P2.11, P2.12 | done | Recursion instead of the heap visitor and `HirFrame` stack (module header). Every `syntax.jsonl` record agrees, classes included. |
| `hir/print.rs` | 256 | `Leangrep/RegexSyntax/Hir/Print.lean` | P2.9 | done | Direct recursion in the visitor's order; `Printer`/`PrinterBuilder` not ported. `ToString Hir` is Rust's `Display`. The 10 tests are in `syntax-hir-build`; the 71 `roundtrip` calls parse, print and parse again as in Rust (P10R.8), and also print a hand-built HIR. |
| `hir/visitor.rs` | 130 | - | - | skipped | Same reason as `ast/visitor.rs`. |
| `hir/literal.rs` | 888 | `Leangrep/RegexSyntax/Hir/Literal.lean` | P12.4a, P12.4b | done | Literal extraction: `Seq`, `Literal`, `PreferenceTrie`, `rank` (P12.4a, session 123), `Extractor`, `ExtractKind` (P12.4b, session 124); operations return the new value and do not drain `other` (module header); prefilters and grep-regex's inner literals need it. Checked against `testdata/golden/literal.jsonl`. |
| `unicode.rs` | 610 | `Leangrep/RegexSyntax/Unicode.lean` | P2.7, P2.8 | done | P2.7: `SimpleCaseFolder`, `perl_word`, `perl_space`, `perl_digit`, `hir_class`, `is_word_character`, `ClassQuery::canonicalize` and the name lookups, `symbolic_name_normalize`, `property_set`. P2.8: `class`, `ages`, `gencat`, `script`, `script_extension`, `bool_property`, `gcb`, `wb`, `sb`; every golden query of `unicode-class.jsonl` agrees. Errors that need a feature to be off are not ported. `class` comes after its helpers (Lean needs a definition before its use). P12.9: `is_word_character` answers ASCII with `isWordByte` alone. |
| `unicode_tables/` | 33,292 | `Leangrep/RegexSyntax/UnicodeTables.lean + UnicodeTables/*.txt` | P2.2, P2.7 | done | Generated by `scripts/gen-unicode-tables.py`, one text file per Rust module plus `manifest.txt`, embedded with `include_str` and decoded at first use (D-007). Every module regex-syntax compiles by default; `perl_decimal` and `perl_space` are not (duplicates compiled only with features off). Its `hex` decoder also reads the AST parser's hex escapes (P10R.10). |
| `utf8.rs` | 295 | `Leangrep/RegexSyntax/Utf8.lean` | P2.13 | done | Iterator is a value (`next` returns the sequence and the rest; `toArray` collects); labelled loops become push-and-pop on the range stack, same order. `Utf8Sequence` variants hold separate fields; `Debug` is `ToString`. Tests in `syntax-utf8`. |
| `parser.rs` | 76 | `Leangrep/RegexSyntax/Parser.lean` | P2.12 | done | `ParserBuilder` and `Parser` are one structure holding the two configurations (each step builds its state per call). Every `syntax.jsonl` record with an HIR goes through `Parser.parse`. |
| `lib.rs` | 206 | `Leangrep/RegexSyntax.lean` | P2.2, P2.12 | done | `escape`, `escape_into` (returns the extended buffer) and `api` here; `is_meta_character`, `is_escapeable_character` are in `Ast/Parse.lean` (the crate root imports the parser); `is_word_byte`, `is_word_character` are in `Unicode.lean` (P2.7); `try_is_word_character` not ported (cannot fail). Tests `escape_meta`, `word_byte`, `word_char` in `syntax-types`. |
| `error.rs` | 190 | `Leangrep/RegexSyntax/Error.lean` | P1.3 | done | Error type; `Formatter` (caret lines) not ported, message only. |
| `rank.rs` | 258 | `Leangrep/RegexSyntax/Rank.lean` | P12.4a | done | Byte frequency ranks; `Seq`'s preference optimisation and `Literal` read them (`literal.rs:1886`, `:2152`), so no longer skipped (session 118). |
| `debug.rs` | 81 | - | - | skipped | Rust `Debug` helpers. |
| `either.rs` | 5 | - | - | skipped | Rust helper type. |

## regex-automata 0.4.15

Rust paths are relative to `reference/regex-automata-0.4.15/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `util/primitives.rs` | 443 | `Leangrep/RegexAutomata/Util/Primitives.lean` | P1.4 | done | `NonMaxUsize`, byte encodings and iterators not ported. |
| `util/search.rs` | 529 | `Leangrep/RegexAutomata/Util/Search.lean` | P1.4 | done | Builders and setters merged into `set*`. P12.8b: `Input.haystackStart`, not Rust's, the logical haystack's start for look-around (module header). |
| `util/look.rs` | 928 | `Leangrep/RegexAutomata/Util/Look.lean` | P3.2, P3.3, P15.6, P15.7 | done | `LookMatcher` (namespace `Util.Look`) with the line terminator, `matches`, `matchesSet` and all 18 assertions. `Look` and `LookSet` are regex-syntax's `Hir.Look` and `Hir.LookSet` (Rust copies them only for builds without regex-syntax). `is_word_char` is the regex-syntax-table variant only (`IsWordChar`, before `LookMatcher`); `\B` and the Unicode half assertions reuse the scalar value they already decoded. `add_to_byteset` returns the set (P15.6). `read_repr` and `write_repr` (P15.7) take a buffer and an offset, defined in `Hir.LookSet`'s namespace. Not ported: `available` and `UnicodeWordBoundaryError` (cannot fail here). P12.8b: the assertions that look back take the logical haystack's start (default 0). P12.9: `IsWordChar.after`/`before` answer an ASCII neighbour byte without decoding and serve all six Unicode word assertions. |
| `util/captures.rs` | 626 | `Leangrep/RegexAutomata/Util/Captures.lean` | P3.4 | done | `Captures` is `Util.Captures`, with `Captures.GroupInfo` and `Captures.GroupInfoError` in its namespace (D-021). `GroupInfo` is `GroupInfoInner` without the `Arc`; slots are `Option Nat`; iterators are arrays; no `slots_mut` (update the field). Not ported: `interpolate_*` (`util/interpolate.rs` skipped), `extract`, `extract_bytes`, `memory_usage`, the `Debug` impls. |
| `util/sparse_set.rs` | 131 | `Leangrep/RegexAutomata/Util/SparseSet.lean` | P3.9, P15.8 | done | Methods return the new set. `SparseSets` (P15.8): `new`, `resize`, `clear`, `swap`. `add` (P12.3): `insert` after its `contains` test, without the pair. Not ported: `memory_usage`, the iterator type. |
| `util/iter.rs` | 321 | `Leangrep/RegexAutomata/Util/Iter.lean` | P3.10 | done | `Searcher` (`try_advance`, `try_advance_half`) in `StateT` over any monad with `ExceptT` errors. Iterator types not ported: an engine's iterator is a value with `next` (`PikeVM.FindMatches`). `advance`/`advance_half` (panic on error) left to callers. `collect` (Lean only) is every engine iterator's `toArray` (P10R.10). |
| `util/empty.rs` | 203 | `Leangrep/RegexAutomata/Util/Empty.lean` | P3.9, P15.4 | done | Ported early (a single UTF-8 search needs it). `find` runs in a monad with `ExceptT`. `skip_splits_rev` came with the DFA's reverse search (P15.4). |
| `util/utf8.rs` | 94 | `Leangrep/RegexAutomata/Util/Utf8.lean` | P1.4, P3.3 | done | `is_boundary`, `decode`, `decode_last` over `bytes[start:stop]`. Not bstr's decoders: `decode_last` does not check that the scalar value ends at `stop` (`"☃\x80"` gives `Ok('☃')`), and look-around shows it. The validity check of `decode` is bstr's `decode` over exactly `len` bytes. `is_word_byte` is regex-syntax's; `next` is commented out in Rust. |
| `util/syntax.rs` | 187 | `Leangrep/RegexAutomata/Util/Syntax.lean` | P3.11 | done | Its `Config` is `SyntaxConfig` in `RegexAutomata/Api.lean` (P1.4), so no setters or getters; `apply*` return the updated options. |
| `util/unicode_data/` | 806 | - | - | skipped | Duplicate of regex-syntax's `perl_word` table; reuse that one. |
| `util/prefilter/mod.rs` | 314 | `Leangrep/RegexAutomata/Util/Prefilter.lean` | P12.5, P12.11 | done | `Prefilter`, `Choice` (an inductive in place of the trait objects), `prefixes`, `suffixes` (session 125). `Choice::new` skips Teddy and Aho-Corasick and enables `ByteSet` on its own (module header, D-013). `Choice.rabinKarp` for several needles with one longer than a byte (P12.11, session 145; `isFast` false). Not ported: `from_hir_prefix`, `from_hirs_prefix`, `memory_usage`. |
| `util/prefilter/memchr.rs` | 168 | `Leangrep/RegexAutomata/Util/Prefilter.lean` | P12.5 | done | `Choice.memchr`, `memchr2`, `memchr3`; `prefix` also checks the span is not empty (module header). |
| `util/prefilter/memmem.rs` | 82 | `Leangrep/RegexAutomata/Util/Prefilter.lean` | P12.5, P12.7 | done | `Choice.memmem` holds a `Memchr.memmem.Finder` built once (P12.7). |
| `util/prefilter/byteset.rs` | 52 | `Leangrep/RegexAutomata/Util/Prefilter.lean` | P12.5 | done | `Choice.byteSet`, a 256-byte table. |
| `util/prefilter/aho_corasick.rs` | 100 | - | - | skipped | Aho-Corasick is not ported (D-013); `Choice.new` skips it, as Rust does without `perf-literal-multisubstring`. |
| `util/prefilter/teddy.rs` | 103 | - | - | skipped | SIMD (out of scope); `Choice.new` skips it, as Rust does without `perf-literal-multisubstring`. |
| `util/alphabet.rs` | 701 | `Leangrep/RegexAutomata/Util/Alphabet.lean` | P15.1 | done | Namespace `Util.Alphabet` (keeps `Unit` apart from Lean's). `Unit` is an inductive with Rust's constructors; `eoi` does not assert. `ByteSet` is one 256-bit `Nat`; `fromBytes` keeps Rust's quirk (D-024). Iterators are arrays; `representatives` takes the first byte and the optional end. `writeTo`/`fromBytes` take a buffer and an offset; `ByteSet.writeTo` little-endian only. Not ported: `BitSet`'s `Debug`. |
| `util/determinize/` | 832 | `Leangrep/RegexAutomata/Util/Determinize.lean`, `Util/Determinize/State.lean` | P15.7, P15.8 | done | `state.rs` (P15.7): Rust's byte format kept; `Repr` is `ReprSlice`, no `Debug`, no `Ord`, since its length feeds the size limits. `mod.rs` (P15.8): `next`, `epsilon_closure`, `add_nfa_states`, `set_lookbehind_from_start`, scratch space passed in and returned; `next` after the two it calls; no `Dense` NFA state. |
| `util/start.rs` | 160 | `Leangrep/RegexAutomata/Util/Start.lean` | P15.2, P16.4 | done | P15.2: `Start`, `StartByteMap` (`new`, `get`, `fromBytes`), `Config` (setters are `setLookBehind`, `setAnchored`); P15.3: `Start.toDebug`. P16.4: `StartByteMap.writeTo`. `StartByteMap`'s `Debug` not ported. |
| `util/wire.rs` | 573 | `Leangrep/RegexAutomata/Util/Wire.lean` | P15.1, P15.2, P16.4 | done | Reading half (P15.1, P15.2): every `DeserializeError` kind with its text, `read_label`, `read_endianness_check`, `read_version`, the `u16`/`u32`/`u128` readers, pattern and state ID readers, `mul`, `add`, `shl` (64-bit `usize`), `padding_len`; `SerializeError`, `LE::write_u128`. P16.4: `write_label` (and `_len`), `write_endianness_check`, `write_version`, `write_pattern_id`, `write_state_id`, `LE::write_u16`, `write_u32`. Readers take a buffer and an offset. Little-endian only; no alignment helpers (D-024). |
| `util/pool.rs` | 391 | - | - | skipped | Thread-safe cache pool; single-threaded here. |
| `util/lazy.rs` | 187 | - | - | skipped | Lazy statics. |
| `util/int.rs` | 197 | - | - | skipped | Integer conversion helpers; `Nat` and the fixed-width types' own conversions do it in Lean. |
| `util/memchr.rs` | 80 | - | - | skipped | Re-export shim; use `Leangrep/Memchr.lean`. |
| `util/escape.rs` | 61 | - | - | skipped | Rust `Debug` helpers. `DebugByte` is `debugByte` in `Util/Search.lean` (used by `MatchError` and `Transition.toDebug`). |
| `util/interpolate.rs` | 189 | - | - | skipped | ripgrep uses grep-matcher's own interpolation. |
| `util/mod.rs` | 53 | - | - | skipped | Module glue. |
| `nfa/thompson/nfa.rs` | 653 | `Leangrep/RegexAutomata/Nfa/Thompson/Nfa.lean` | P3.5, P15.6, P15.8 | in progress | `Inner` merged into `NFA`; no `Dense`; byte classes (fields `byteClassSet`, `byteClasses`, accessors with a `?`, D-021) and the last line of `Debug` since P15.6; `matches_unit` of `Transition` and `SparseTransitions` since P15.8; `always_match`/`never_match` live in `Builder.lean`; `new`/`new_many`/`config`/`compiler` live in `Compiler.lean`. |
| `nfa/thompson/builder.rs` | 439 | `Leangrep/RegexAutomata/Nfa/Thompson/Builder.lean` | P3.5 | done | Fallible methods in `BuilderM` (`StateT Builder (Except BuildError)`); byte counts use Rust's 64-bit sizes. |
| `nfa/thompson/error.rs` | 120 | `Leangrep/RegexAutomata/Nfa/Thompson/Error.lean` | P3.5, P14.1 | done | No `Word` kind. `UnsupportedCaptures` since P14.1. |
| `nfa/thompson/compiler.rs` | 857 | `Leangrep/RegexAutomata/Nfa/Thompson/Compiler.lean` | P3.6a to P3.8, P14.1 | done | Forward and reverse (P14.1); no `shrink` option, the port always compiles as `shrink(false)` (D-024). The direction-dependent leaf compilers read `reverse` from the builder. Repetition and Unicode classes checked against the oracle (P3.7, P3.8). `Utf8State` is inlined into `Utf8Compiler`, new for each class. `ThompsonRef` is in `LiteralTrie.lean`. `c_concat` takes a length and an index function, so a huge repetition count stops at the size limit (P10R.5). |
| `nfa/thompson/map.rs` | 127 | `Leangrep/RegexAutomata/Nfa/Thompson/Map.lean` | P3.8, P14.1 | done | `Utf8BoundedMap` and `Utf8SuffixMap` (Rust's hashes and slot counts, no version counter: a new map per class). |
| `nfa/thompson/pikevm.rs` | 864 | `Leangrep/RegexAutomata/Nfa/Thompson/PikeVM.lean` | P3.9, P3.10, P12.5 | done | `Config` (with `pre` since P12.5), `Builder` (`syntax` since P3.11), `Cache`, the search loop, `is_match`, `find`, `captures`, `search`, `search_slots`; searches run in `StateM Cache`. `find_iter`/`captures_iter` return values with `next` and `toArray`. Not ported: `which_overlapping_matches` (overlapping search, unused by ripgrep), `memory_usage`. P12.5 (done): the prefilter (`Config::prefilter` and its skip in `search_imp`). P12.3 (done): no allocation per byte; a search threads one flat `SearchState`, and slots and stack frames are numbers (module header). |
| `nfa/thompson/backtrack.rs` | 604 | `Leangrep/RegexAutomata/Nfa/Thompson/Backtrack.lean` | - | not started | Performance only (D-006). Not planned: in P12.8a (session 128) explicit captures are 19.9% of `one_only_matching` (0.150 s; its count-only twin 0.075 s), and slot copying 5.5 to 6.6% of the PikeVM-bound cases. |
| `nfa/thompson/range_trie.rs` | 528 | - | - | skipped | Only reached with `shrink(true)` in a reverse compilation, which rg never sets; minimised DFAs come out the same without it (D-024). |
| `nfa/thompson/literal_trie.rs` | 239 | `Leangrep/RegexAutomata/Nfa/Thompson/LiteralTrie.lean` | P3.6a, P14.1 | done | Forward and reverse. Ported because `compile_alternation` expects its states (PLAN.md P3.6a note). `compile_to_hir` is in the test. |
| `nfa/thompson/mod.rs` | 73 | - | - | skipped | Module glue. |
| `nfa/mod.rs` | 48 | - | - | skipped | Module glue. |
| `meta/regex.rs` | 810 | `Leangrep/RegexAutomata/Meta/Regex.lean` | P3.11, P12.5 | done | Over `Strategy` (`Pre` or `Core`); `is_accelerated` since P12.5. Its `Config` is in `RegexAutomata/Api.lean` (P1.4); `configure` replaces it. No cache pool: plain searches use a new cache, `*With` ones run in `StateM Cache`. `RegexInfo` and `Cache` are in `Meta/Strategy.lean`. Not ported: `split`, `splitn`, `which_overlapping_matches`, `memory_usage`. |
| `meta/strategy.rs` | 1,494 | `Leangrep/RegexAutomata/Meta/Strategy.lean` | P3.11, P14.2, P12.5, P17.5 | in progress | `Strategy` is an inductive of `Pre` and `Core` (no trait). `strategy::new` with its prefilter choice, `Pre` (`from_prefixes`), `Core` on the PikeVM with the prefilter, `is_accelerated` (P12.5, session 125). Skipped: `Pre::from_alternation_literals` (Aho-Corasick, D-013) and the reverse strategies (D-006). `Core::new` builds the reverse NFA as Rust does (P14.2), unused by any search. One known divergence (TESTING.md): match bounds where rg uses `ReverseSuffix` (D-022). Planned, P17.5: `Core` tries the lazy DFA first (`try_search_mayfail`, the fallback on a quit or give-up, the capture search on the match's span); the reverse NFA gets its use. |
| `meta/error.rs` | 133 | `Leangrep/RegexAutomata/Meta/Error.lean` | P3.11, P17.5 | in progress | `ast`/`hir` are one `syntax`. Planned, P17.5: `RetryFailError` and its conversion from `MatchError`. Not planned: `RetryError`, `RetryQuadraticError` (reverse strategies). |
| `meta/wrappers.rs` | 1,103 | `Leangrep/RegexAutomata/Meta/Strategy.lean` | P3.11, P17.5 | in progress | Wrappers that choose among engines (D-006). Ported: `PikeVMEngine::new` (`pikevmEngineNew`). Planned, P17.5: `Hybrid`, `HybridEngine` (`new`, `try_search`, `try_search_half_fwd`, `try_search_half_rev`), `HybridCache`. Not planned (D-031): `DFA`, `ReverseHybrid`, `ReverseDFA`, `OnePass`, `BoundedBacktracker`, the `*_stopat` and `*_limited` searches. |
| `meta/limited.rs` | 204 | - | - | skipped | Bounded reverse DFA search, called only by `ReverseSuffix` and `ReverseInner` (D-006, D-031). |
| `meta/stopat.rs` | 184 | - | - | skipped | DFA search helper of `ReverseInner` (D-006, D-031). |
| `meta/reverse_inner.rs` | 141 | - | - | skipped | Reverse-inner strategy (D-006). |
| `meta/literal.rs` | 51 | - | - | skipped | Detects pure literal alternations for Aho-Corasick (D-013). |
| `meta/mod.rs` | 55 | - | - | skipped | Module glue. |
| `dfa/sparse.rs` | 1,335 | `Leangrep/RegexAutomata/Dfa/Sparse.lean` | P15.3, P15.4, P16.4 | done | P15.3 done: `from_bytes` with its validation, state decoding (`State.nextOff` is Rust's `next`), `Debug`, the non-search `Automaton` methods as plain functions. P15.4 done: the `Automaton` instance. P16.4 done: `from_dense`, `StartTable::from_dense_dfa`, `write_to` of the DFA and its parts, `to_bytes_little_endian`; dense's `to_sparse` is defined here. Not ported: `new`, `always_match`, `never_match` of the sparse DFA, `StateMut` as a type. No prefilter. |
| `dfa/automaton.rs` | 452 | `Leangrep/RegexAutomata/Dfa/Automaton.lean` | P15.3, P15.4 | done | `StartError`, `fmt_state_indicator`, the class (required methods, and `universal_start_state` and `accelerator` as fields with defaults), `start_state_forward`/`_reverse`. `try_search_fwd`/`_rev` live in `Dfa/Search.lean` (import cycle). Not planned: the overlapping searches, `get_prefilter` (Phase 12). |
| `dfa/search.rs` | 523 | `Leangrep/RegexAutomata/Dfa/Search.lean` | P15.4 | done | `find_fwd`, `find_rev` and their helpers, and the trait's `try_search_fwd`/`_rev`; one step per iteration, no prefilter branches; reverse searches honour `Input.haystackStart` and keep the accelerator at or above `input.start` (P12R.3). Not planned: the overlapping searches. |
| `dfa/special.rs` | 255 | `Leangrep/RegexAutomata/Dfa/Special.lean` | P15.2, P16.1, P16.4 | done | P15.2: `DEAD` (from `dfa/mod.rs`), `Special` with `fromBytes`, `validate`, `validateStateLen`, the six predicates, `matchLen`, `matches`/`accels`/`starts`. P16.1: `new`, `remap`, `set_max`, `set_no_special_start_states`, `accel_len`. P16.4: `write_to`. |
| `dfa/start.rs` | 49 | `Leangrep/RegexAutomata/Dfa/Start.lean` | P15.2, P16.4 | done | P15.2: `StartKind` (`fromBytes`, `hasUnanchored`, `hasAnchored`). P16.4: `write_to`. |
| `dfa/accel.rs` | 268 | `Leangrep/RegexAutomata/Dfa/Accel.lean` | P15.4, P16.2, P16.4 | done | The two searches over `Leangrep/Memchr.lean` (P15.4); `Accels` (owned, `add`, `needles`) and `Accel` as its needles (P16.2); `write_to` (P16.4). Not planned: the reader and `validate`. |
| `dfa/dense.rs` | 2,139 | `Leangrep/RegexAutomata/Dfa/Dense.lean`, `Dfa/Determinize.lean` (the `Builder`) | P15.2, P16.1, P16.2, P16.3, P16.4 | done | `Flags` (P15.2). P16.1: `Config`, tables (`TransitionTable`, `StartTable`, `MatchStates`), `State` and its iterators, `shuffle`, `set_universal_starts`, `Debug` (both forms), the `Automaton` instance, `BuildError`; `Builder`, `new`, `always_match`, `never_match` in `Determinize.lean` (Lean modules cannot import each other). P16.2: `accelerate`, `accelerator`, `MatchStates::to_map`. P16.3: `remap_state`, `truncate_states`, `minimize` (in `Minimize.lean`). P16.4: `write_to` of the DFA and its tables, `to_bytes_little_endian` (no padding); `to_sparse` in `Sparse.lean`. Not planned: `from_bytes` and the tables' `validate`, the prefilter option. |
| `dfa/determinize.rs` | 338 | `Leangrep/RegexAutomata/Dfa/Determinize.lean` | P16.1 | done | The worklist over `Util/Determinize.lean`, a `StateT` runner. `determinize_size_limit` counts lengths, not `Vec` capacities (D-024, `ponytail`). |
| `dfa/remapper.rs` | 101 | `Leangrep/RegexAutomata/Dfa/Remapper.lean` | P16.1 | done | `Remappable` a class whose methods return the DFA; no one-pass impl. |
| `dfa/minimize.rs` | 323 | `Leangrep/RegexAutomata/Dfa/Minimize.lean` | P16.3 | done | Hopcroft's algorithm in Rust's order; `StateSet` as a sorted array with value semantics. |
| `dfa/regex.rs` | 239 | `Leangrep/RegexAutomata/Dfa/Regex.lean` | P16.2, P16.4 | done | P16.2: `Regex` over any `Automaton`, `try_search`, `is_match`, `find`, `find_iter`, `Builder` (dense). P16.4: `build_many_sparse`, `build_sparse`, `new_sparse`, `new_many_sparse`. |
| `dfa/onepass.rs` | 1,189 | - | - | skipped | One-pass DFA (D-006). |
| `dfa/mod.rs` | 31 | - | - | skipped | Module glue. |
| `../tests/dfa/suite.rs` | 380 | `Tests/RegexSuite.lean` | P16.2, P16.3, P16.4 | done | One engine per Rust test, named `dfa-<test>`; the three `unminimized` ones (P16.2), `minimized_default` and `minimized_no_byte_class` (P16.3), `sparse_unminimized_default` and `sparse_serialization_unminimized_default` (P16.4). Not planned: the two prefilter tests, `unminimized_nfa_shrink`, `serialization_unminimized_default`, the `which` expansion. |
| `../tests/dfa/api.rs`, `regression.rs` | 180 | `Tests/AutomataDfa.lean` | P16.2, P16.3, P16.4 | done | P16.2: `quit_fwd` (first assertion), `quit_rev`, `unicode_word_implicitly_works`. P16.3: `minimize_sets_correct_match_states` of `regression.rs`. P16.4: `universal_start_search`. `quit_panics` is not planned (a Rust setter panic). |
| `hybrid/id.rs` | 111 | `Leangrep/RegexAutomata/Hybrid/Id.lean` | P17.1 | done | `LazyStateID` with Rust's tag bits, `LazyStateIDError` (D-031). The doc example waits for P17.3's searches. |
| `hybrid/error.rs` | 159 | `Leangrep/RegexAutomata/Hybrid/Error.lean` | P17.1 | done | `BuildError`, `StartError`, `CacheError` with Rust's texts; `CacheError` is one value (Rust's unit struct). |
| `hybrid/dfa.rs` | 1,240 | `Leangrep/RegexAutomata/Hybrid/Dfa.lean` | P17.1, P17.2, P17.3 | in progress | P17.1 (done): `Config` (no setters but `prefilter`; no `quit` setter, `quit_panics`), `Builder`, `DFA`, `MIN_STATES`, `minimum_lazy_state_id`, `minimum_cache_capacity`. P17.2: `Cache`, `Lazy`, `LazyRef`, `StateSaver`, start states, `next_state`, clearing. P17.3: `try_search_fwd`/`_rev`. Not planned: the overlapping searches, `OverlappingState`, `try_which_overlapping_matches`. One approximation: the stack's capacity in `memory_usage` (D-031). |
| `hybrid/search.rs` | 553 | `Leangrep/RegexAutomata/Hybrid/Search.lean` | P17.3 | not started | `find_fwd`, `find_rev` and their helpers, with the prefilter branches (D-031); one step per iteration. Not planned: `find_overlapping_*`. |
| `hybrid/regex.rs` | 250 | `Leangrep/RegexAutomata/Hybrid/Regex.lean` | P17.4 | not started | `Regex` (forward and reverse lazy DFA), its `Cache` and `Builder`, `try_search`, `find_iter`. |
| `hybrid/mod.rs` | 9 | - | - | skipped | Module glue. |
| `../tests/hybrid/suite.rs` | 253 | `Tests/RegexSuite.lean` | P17.4 | not started | One engine per Rust test, named `hybrid-<test>`, each compiled regex on one cache. Not planned: `nfa_shrink` (D-024), the `which` expansion, overlapping searches. |
| `../tests/hybrid/api.rs` | 108 | `Tests/AutomataHybrid.lean` | P17.3 | in progress | `too_many_cache_resets_cause_quit`, `quit_fwd` (first assertion), `quit_rev`, `unicode_word_implicitly_works` (its build is checked since P17.1; its search is P17.3's). `quit_panics` is not planned (a Rust setter panic). |
| `lib.rs` | 510 | `Leangrep/RegexAutomata.lean` | P3.11 | done | Module glue; the Lean crate root defines `api` (`Api.lean`). |
| `macros.rs` | 15 | - | - | skipped | Rust macros. |

## grep-matcher (ripgrep/crates/matcher)

Rust paths are relative to `reference/ripgrep/crates/matcher/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `src/lib.rs` | 779 | `Leangrep/Matcher.lean` | P1.5, P4.1, P17.6a | in progress | Types, `Captures` (with `interpolate`) and `Matcher` classes with overridable defaults (P1.5); the provided methods as functions after the class, with callbacks in any monad (P4.1). `try_find_iter` is not overridable (`RegexMatcher` overrides it only for speed). The `impl Matcher for &M` and `Box<M>` forwarding is not needed. P12.8b (session 129): `findWindow` and `findCandidateLineWindow`, not Rust's, search `haystack[start..]` without a copy; their defaults copy (module header). Planned, P17.6a (PR-12, A-22): the class gets a cache type and `newCache`; the searching methods and the functions built on them take and return the cache. |
| `src/interpolate.rs` | 109 | `Leangrep/Matcher/Interpolate.lean` | P4.1 | done | `append` and `nameToIndex` are pure functions; `dst` is passed in and returned. |
| `tests/` | 275 | `Tests/Matcher.lean` | P4.1 | done | All 10 tests; the test matchers run on the `meta` facade instead of the `regex` crate. |

## grep-regex (ripgrep/crates/regex)

Rust paths are relative to `reference/ripgrep/crates/regex/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `config.rs` | 230 | `Leangrep/GrepRegex/Config.lean`, `GrepRegex/Api.lean` | P1.5, P4.2 | done | `Config` with defaults in `Api.lean` (P1.5); `ConfiguredHIR` in `Config.lean` (P4.2). |
| `ast.rs` | 111 | `Leangrep/GrepRegex/Ast.lean` | P4.2 | done | `char::is_uppercase` from regex-syntax's `Uppercase` table. |
| `strip.rs` | 81 | `Leangrep/GrepRegex/Strip.lean` | P4.2 | done |  |
| `ban.rs` | 50 | `Leangrep/GrepRegex/Ban.lean` | P4.2 | done |  |
| `non_matching.rs` | 71 | `Leangrep/GrepRegex/NonMatching.lean` | P4.2 | done |  |
| `error.rs` | 61 | `Leangrep/GrepRegex/Error.lean` | P4.2 | done | Messages without Rust's caret lines (D-015). |
| `matcher.rs` | 265 | `Leangrep/GrepRegex/Matcher.lean` | P4.3, P12.6, P17.6a | in progress | Single-field setters are `Config` field updates. `fast_line_regex` and both branches of `find_candidate_line` (P12.6, session 126); `candidate_lines` (ignored in Rust) passes. P12.8b: overrides the two window methods with `Input.haystackStart`. Planned, P17.6a: the cache is a `Meta.Cache` per regex, through the `*With` searches. |
| `literal.rs` | 426 | `Leangrep/GrepRegex/Literal.lean` | P12.6 | done | `InnerLiterals`, grep-regex's own `Extractor` and `TSeq` (session 126); its 14 tests in `grep-regex`. Extraction also runs where rg's Teddy would call the regex accelerated (module header, D-013). |
| `lib.rs` | 16 | `Leangrep/GrepRegex.lean` | P4.3 | done | `GrepRegex.api`. |

## grep-searcher (ripgrep/crates/searcher)

Rust paths are relative to `reference/ripgrep/crates/searcher/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `sink.rs` | 338 | `Leangrep/Searcher/Sink.lean` | P1.6, P5.1 | done | Types and `Sink` class (P1.6), `SinkMatch.lines` (P5.1). `SinkContext.lines` is `cfg(test)` in Rust, not ported. `SinkError` is `String` (D-005). `sinks` module not ported (rg does not use it). |
| `lines.rs` | 124 | `Leangrep/Searcher/Lines.lean` | P5.1 | done | `LineIter`, `LineStep` are values whose `next` returns the advanced iterator; free functions in namespace `Lines`. `LineStep.matches` (Lean only) is the `for` loop for Rust's `while let Some(line) = stepper.next_match(buf)` (P10R.10). |
| `testutil.rs` | 532 | `Tests/SearcherUtil.lean` | P5.2 | done | `SearcherTester.test` takes the strategies to run as a list; `KitchenSink` asserts are sink errors; no `filter`, `print_labels`. Every strategy runs every configuration since P11.6 (`Strategy.handles` is gone). |
| `searcher/core.rs` | 636 | `Leangrep/Searcher/Core.lean` | P5.3 to P5.5, P11.5, P11.6, P17.6b | in progress | Whole file ported in P5.3; context and passthru tested (P5.4), binary quit tested (P5.5), all through both strategies (P5.7); `CoreM` state monad; definitions in dependency order. `find`, `matched` (the multi-line strategy's calls) in P11.6. `stop_on_nonmatch` tested through `--stop-on-nonmatch` (P11.5). P12.8b: `find` and `findByLineFast` search windows of the buffer, not copies of its rest. P12.2 (session 120): `callSink` takes the core apart before a sink call and `finish` goes through it, so the sink (and a printer's output) is not shared during the call. Planned, P17.6b: `Core` keeps the matcher's cache between calls. |
| `searcher/glue.rs` | 293 | `Leangrep/Searcher/Glue.lean` | P5.3, P5.7, P11.6, P17.6b | in progress | `SliceByLine` (P5.3), `ReadByLine` (P5.7), `MultiLine` (P11.6; `last_match` is passed and returned, `find` searches the window `slice[pos..]`, D-025; a copy until P12.8b). `ReadByLine.run` also returns the line buffer (P10R.3). All the tests but `scratch` (no assertions) are ported, each through both strategies. P12.8b (session 129) replaced the copy with a window (PR-8). Planned, P17.6b: passes the matcher's cache in and hands it back. |
| `line_buffer.rs` | 284 | `Leangrep/Searcher/LineBuffer.lean` | P5.6, P12.7 | done | Also holds `DEFAULT_BUFFER_CAPACITY`. Builder is `LineBuffer.Config`; `LineBufferReader` owns its reader and buffer. `replaceBytes` uses `memchr` as Rust's does (P12.7). |
| `searcher/mod.rs` | 566 | `Leangrep/Searcher/Searcher.lean`, `Searcher/Api.lean`, `Leangrep/Searcher.lean`, `Searcher/IO.lean` | P1.6, P5.7, P11.6, P11.14b, P11.15c, P11.18, P12R.2a, P17.6b | in progress | Types, `Config` and query methods (P1.6); `search_reader`, `search_slice`, `check_config`, `Config::line_buffer` in the crate root, `search_path`, `search_file` in `Searcher/IO.lean` (P5.7). The line buffer is not in `Searcher`: `searchReaderWith`, `searchPath` and `searchFile` take it and return it, and the caller keeps it between searches (P10R.3, D-005). `Searcher.Stdin` in `Searcher/IO.lean` ports the 8 KiB `BufReader` of Rust's `Stdin` (P10R.3), filled by one `read(2)` at a time (`Os.IO.readStdin`, P12R.2a). Transcoding is encoding_rs_io's `DecodeReaderBytes` (`Leangrep/EncodingRsIo.lean`), built in `searchReaderWith` as `SearcherBuilder::build` does, in place of the `BomReader` of earlier tasks (P11.14b, D-028, D-029); `slice_has_bom` is `Encoding::for_bom`; mmap skipped. The multi-line branches of `search_reader` and `search_slice` and `fill_multi_line_buffer_from_reader` (`fillMultiLineBufferFromReader`) in P11.6; `fill_multi_line_buffer_from_file` is `searchFile` through `searchReaderWith`, which differs only in running `check_config` (`Searcher/IO.lean` header). `searchPath` opens its file through `Os.IO.openRead` (bytes, a name that is not valid UTF-8), and the reader built from that file is the P11.14b one (P11.15c, A-18, D-030). Planned, P17.6b: the searches take the matcher's cache and return it (`Searcher/Api.lean`, PR-12). |
| `searcher/mmap.rs` | 69 | - | - | skipped | mmap (out of scope). |
| `lib.rs` | 89 | `Leangrep/Searcher.lean` | P5.7 | done | Re-exports only; the crate root holds the entry points of `searcher/mod.rs` and `Searcher.api`. |
| `macros.rs` | 22 | - | - | skipped | Rust macros. |

## encoding_rs 0.8.35, encoding_rs_io 0.1.7

Added in session 110 (DECISIONS.md A-17, D-028; D-002 as amended): rg transcodes a file that
starts with a UTF-16 BOM through these two crates. P11.14a fetched them into `reference/`.
Rust paths are relative to `reference/`. Code lines are counted for the whole file; only the
UTF-16 decoding path and the reader that drives it are ported.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `encoding_rs-0.8.35/src/lib.rs` | 2,010 | `Leangrep/EncodingRs.lean` | P11.14a | done | `Encoding` (`UTF_8`, `UTF_16LE`, `UTF_16BE` only), `for_bom`, `new_decoder_with_bom_removal` (`none` for `UTF_8`), `Decoder`, `DecoderLifeCycle` (six states), `DecoderResult`, `CoderResult` (in `EncodingRs/Handles.lean`), `max_utf8_buffer_length`, `decode_to_utf8_without_replacement`, `decode_to_utf8`. A call takes `src[start:stop]`, a room and `last` and returns `Decoded` (result, `read`, the written bytes, `hadErrors`, the new decoder). Not ported: other encodings, encoders, `new_decoder`, `BomHandling`, `decode_to_utf16`, `decode_to_str`, `decode_to_string`, the life-cycle states that only sniffing or a UTF-8 decoder reach. |
| `encoding_rs-0.8.35/src/macros.rs` | 1,474 | `Leangrep/EncodingRs.lean`, `EncodingRs/Utf16.lean` | P11.14a | done | `public_decode_function!` (the BOM life cycle and its helpers, without `after_two_potential_bom_bytes`: only UTF-8 reaches it), `decoder_function!`, `decoder_functions!` (for the UTF-8 destination), written out once as functions. |
| `encoding_rs-0.8.35/src/utf_16.rs` | 170 | `Leangrep/EncodingRs/Utf16.lean` | P11.14a | done | `Utf16Decoder`. Tests in `encoding-rs`: `test_utf_16_decode` (18 of 20 calls, the UTF-8 part of its helper), the two `near_end` tests; the eight UTF-16-output tests and the encoder test not ported; golden data covers their inputs. |
| `encoding_rs-0.8.35/src/handles.rs` | 1,815 | `Leangrep/EncodingRs/Handles.lean` | P11.14a | done | `ByteSource`, `Utf8Destination` (space checks, writes, `copy_utf16_from`), `convert_unaligned_utf16_to_utf8`, `copy_unaligned_basic_latin_to_ascii` (its portable variant), `UnalignedU16Slice` (native order taken as little-endian). |
| `encoding_rs-0.8.35/src/variant.rs` | 363 | `Leangrep/EncodingRs.lean` | P11.14a | done | `VariantDecoder` with its `Utf16` arm only, and `Encoding::new_variant_decoder`. |
| `encoding_rs-0.8.35/src/testing.rs` | 235 | `Tests/EncodingRs.lean` | P11.14a | done | `decode_without_padding`'s `decode_to_utf8` part (`decode_to_utf8_impl`, `decode_to_utf8_with_boundary`). |
| `encoding_rs-0.8.35/src/` (the other files) | - | - | - | skipped | Other encodings, the UTF-8 decoder, encoders, `mem.rs`, the data tables: `--encoding` and encoding to bytes are out of scope. |
| `cfg-if-1.0.4/src/lib.rs` | - | - | - | skipped | A macro; fetched only so `tools/oracle` builds encoding_rs offline (D-002 as amended). |
| `encoding_rs_io-0.1.7/src/lib.rs` | 237 | `Leangrep/EncodingRsIo.lean` | P11.14b | done | `DecodeReaderBytesBuilder` (`stripBom`, `bomSniffing`; without `encoding` and `bom_override`, `utf8_passthru` always on: D-028), `DecodeReaderBytes` (`read`, `transcode`, `tiny_transcode`, `detect`, `fill`, ported literally so that the read sizes are Rust's), a `Searcher.Reader` instance. 13 of its tests in `encoding-rs-io` (`trans_utf16_bom` without its third block); the ones that set an encoding or need a UTF-8 decoder not ported. D-029. |
| `encoding_rs_io-0.1.7/src/util.rs` | 149 | `Leangrep/EncodingRsIo.lean` | P11.14b | done | `TinyTranscoder`, `BomPeeker` (with its `Reader` instance), `PossibleBom`, `read_full`. Its 10 tests in `encoding-rs-io`. Replaced `BomReader` in `Leangrep/Searcher.lean`. |

## grep-printer (ripgrep/crates/printer)

Rust paths are relative to `reference/ripgrep/crates/printer/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `util.rs` | 398 | `Leangrep/Printer/Util.lean` | P6.1, P11.3, P11.8a, P11.8b, P11.15c, P17.6b | in progress | `Replacer` and `replace_with_captures_in_context` (P11.3); `NiceDuration` (nanoseconds, `Display` `{:0.6}s`; P11.8a); its `Serialize` is in `Printer/Jsont.lean` (P11.8b; `Util` cannot import it); no hyperlink. `MAX_LOOK_AHEAD` (lib.rs) lives here. P11.15c: `PrinterPath.new` writes `Os.encode path` (Rust's `as_bytes`), so a name that is not UTF-8 prints as its bytes. Planned, P17.6b: `findIterAtInContext` and the replacer use the sink's cache. |
| `path.rs` | 92 | `Leangrep/Printer/Path.lean` | P6.1, P11.2 | done | Colours the path when the output takes colour (P11.2). No hyperlinks; the builder is `PathPrinterConfig`. |
| `counter.rs` | 74 | `Leangrep/Printer/Counter.lean` | P6.1, P11.2 | done | Wraps `Output` only (D-005). `WriteColor` passes through, uncounted (P11.2). `takeOutput` is Lean only. |
| `standard.rs` | 1,170 | `Leangrep/Printer/Standard.lean`, `Printer/Api.lean` | P1.6, P6.2, P6.3, P11.2 to P11.4b, P11.7, P11.8a, P17.6b | in progress | `StandardConfig` (P1.6). P6.2: the single-line sink with path, line number, column, byte offset, heading, separators, context, `-o`, per-match, `-M` without preview, binary messages; P6.3 tests context, `-o`, binary messages, max matches, invert (every core-tier single-line test). Tests left for Phase 11 in PROGRESS.md session 43. P11.2: colour (`write_spec`, `write_path`, `write_colored_line`, `write_colored_matches`, the match and line-highlight functions; `in_color_match` is a local). P11.3: replacement (`replace`, the sink's `Replacer`). P11.4a: the `-M`, `--trim`, `-b` and per-match tests. P11.4b: `--max-columns-preview` (`write_exceeded_line`'s preview over bstr's graphemes). P11.7: the four multi-line sink paths (`sink_fast_multi_line`, `sink_slow_multi_line` and its only-matching and per-match helpers); the match index (Rust's `&mut usize`) is a parameter and a result of `write_colored_matches` and `write_exceeded_line`; the 28 multi-line tests. P11.8a: `Stats` in the sink (`matched`, `begin`, `finish`), read from a `MonadClock`; no hyperlinks (skipped). P12.2 (session 120): `withWriter` takes the writer out of the sink before the event writes, so the output so far is not copied per event. P12R.6b (session 143): `exceedsMaxColumns` takes a byte count; the multiline paths do not extract the line to measure it. Planned, P17.6b: the sink keeps a matcher cache (`Printer/Api.lean`, PR-12). |
| `summary.rs` | 440 | `Leangrep/Printer/Summary.lean`, `Printer/Api.lean` | P1.6, P6.4, P11.2, P11.8a, P17.6b | in progress | `SummaryKind` and `SummaryConfig` (P1.6); `Summary`, `SummarySink` (P6.4); the path coloured (P11.2). P11.8a: the sink keeps a `Stats` (the match count of `CountMatches` is `Stats.matches`), and `quiet_with_stats` is ported; no hyperlinks or logging. Planned, P17.6b: the sink keeps a matcher cache. |
| `color.rs` | 270 | `Leangrep/Printer/Color.lean` | P11.1 | done | `UserColorSpec` (`fromStr`), `ColorSpecs`, `ColorError`, `default_color_specs` (written out, not parsed; the path is magenta, not Windows). Getters are fields. |
| `json.rs` | 371 | `Leangrep/Printer/Json.lean`, `Printer/Api.lean` | P11.8b, P17.6b | in progress | `JSON`, `JSONSink` and its `Sink` instance (read from a `MonadClock`, as the others), `SubMatches` as an array; `JSONConfig` is in `Printer/Api.lean` without `pretty` (rg always passes `false`; D-025). The 6 tests of the file, as suite `printer-json`. `record_matches`' pop of an empty match at the end is ported but cannot fire (PROGRESS.md session 101). P12.2 (session 120): no change was needed once the searcher stopped sharing the sink (its `{ self with json := ... }` updates in place). Planned, P17.6b: the sink keeps a matcher cache. |
| `jsont.rs` | 217 | `Leangrep/Printer/Jsont.lean` | P11.8b, P11.15c | done | The messages, `Data` and `base64_standard` (test `base64_basic`); a writer of the JSON text of each, with serde_json's string escapes written by hand (D-025). Also the `Serialize` of `NiceDuration` and `Stats` (Rust: `util.rs`, `stats.rs`), in the printer's field order and in the sorted order `print_stats` has. P11.15c: `Data.ofPath` is `ofBytes (Os.encode path)`: `text` when the bytes are UTF-8, `bytes` when not (`Data::from_path`). |
| `stats.rs` | 120 | `Leangrep/Printer/Stats.lean` | P11.8a, P11.8b | done | `Stats` and `Stats.add` (P11.8a); its `Serialize` is in `Printer/Jsont.lean` (P11.8b). The sinks' clock is `class MonadClock` (PR-4 option A, A-15), also here, with its `Id` instance. Its `IO` instance is `Leangrep/Printer/IO.lean`, a Lean-only module (no Rust file). |
| `hyperlink/` | 653 | - | - | skipped | Terminal hyperlinks (SCOPE.md: skip). |
| `lib.rs` | 75 | `Leangrep/Printer.lean` | P6.4, P11.8b | done | `api`, with `json` (P11.8b, PR-4). `MAX_LOOK_AHEAD` stays in `Printer/Util.lean` (its only user; moving it would make an import cycle). |
| `macros.rs` | 21 | - | - | skipped | Rust macros. |

## grep-cli (ripgrep/crates/cli)

Rust paths are relative to `reference/ripgrep/crates/cli/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `lib.rs` | 206 | `Leangrep/Cli.lean` | P9.4, P11.18 | done | `is_readable_stdin` by `fstat` of descriptor 0 (P12R.2b; the D-014 heuristic is gone); terminal detection is `IO.FS.Stream.isTty` at the call sites. Deprecated `is_tty_*` not ported. Also holds `sanitize_standard_fds` of Rust's runtime (P10R.6; D-014). |
| `wtr.rs` | 96 | `Leangrep/Cli/Wtr.lean` | P9.4, P11.2 | done | `StandardStream` names its buffering and whether it takes colour (`ansi`, decided by the constructors from the `ColorChoice`, `TERM` and `NO_COLOR`; P11.2), `write` flushes when line buffered; block buffering is Rust's 8 KiB `BufWriter`, process-wide (P10R.4). |
| `escape.rs` | 14 | `Leangrep/Cli/Escape.lean` | P11.4a | done | `escape`, `unescape` over bstr's (`Bstr/Escape.lean`); its 11 tests in `cli-escape`. `escape_os`, `unescape_os` not ported (D-008). |
| `human.rs` | 78 | `Leangrep/Cli/Human.lean` | P11.5 | done | Moved from P11.9 (D-025): both size-limit flags parse with it; P11.9a's `--max-filesize` reuses it. `u64` bounds explicit; `From<ParseSizeError> for io::Error` not ported. Suite `cli-human`. |
| `pattern.rs` | 87 | `Leangrep/Cli/Pattern.lean` | P11.11a, P11.15c, P12R.2d | done | Everything but `pattern_from_os` (D-008): `InvalidPatternError`, `patternFromBytes`, `PatternReader` (`feed` validates each complete line of a read, `finish` the last one), `patternsFromReader` (the same over one chunk), `patternsFromPath`, `patternsFromStdin` (`read(2)` into `PatternReader`, so a bad line is reported while the producer is open; `IO (Except String _)`). Its test `bytes` and bstr's `lines_without_terminator` are in suite `cli-pattern` (53 checks), with the `-f` branch of `Patterns.fromLowArgs`. P11.15c: `patternsFromPath` opens through the shim (`Os.IO.withReadFd`; a path that is not UTF-8). |
| `decompress.rs` | 283 | - | - | skipped | Compressed files (out of scope). |
| `process.rs` | 178 | - | - | skipped | Child processes for `--pre` and `-z` (SCOPE.md: skip). |
| `hostname.rs` | 45 | - | - | skipped | Only used by hyperlinks. |

## globset (ripgrep/crates/globset)

Rust paths are relative to `reference/ripgrep/crates/globset/src/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `glob.rs` | 776 | `Leangrep/Globset/Glob.lean`, `Globset/Api.lean` | P1.7, P7.1, P7.2, P12.10a, P12.10b | in progress | Strategies done (P12.10a). `GlobOptions` with defaults done (P1.7). Tokens, parser, `GlobBuilder.build` and the regex string done (P7.1). `GlobMatcher`, `compile_matcher`, and `new_regex` (moved here from `lib.rs`) done (P7.2). `MatchStrategy` and the literal-extraction methods done (P12.10a); `GlobStrategic` is test-only and not ported. |
| `lib.rs` | 859 | `Leangrep/Globset.lean`, `Globset/Api.lean` | P1.7, P7.2, P11.15c, P12.10a, P12.10b | in progress | Strategies done (P12.10a, P12.10b: prefix and suffix on the packed Rabin-Karp), except the multi-pattern regex set (one regex per glob). `Error`, `ErrorKind`, `Candidate` and the `Api` contract (P1.7). `GlobSet` (`Strategy` array), `GlobSetBuilder`, `Candidate` constructors, `escape`, `api` (P7.2). `matches_into` is `matchesCandidate` (sorted, deduplicated; returns a fresh array). P11.15c: `Candidate.new` is `Os.encode path` (the bytes of an OS string; `toUTF8` for a path with no escape). |
| `pathutil.rs` | 46 | `Leangrep/Globset/Pathutil.lean` | P7.2 | done | Unix `normalize_path` only (D-014). |
| `fnv.rs` | 23 | - | - | skipped | Hasher for the strategy tables. |
| `serde_impl.rs` | 63 | - | - | skipped | Serialisation. |

## ignore (ripgrep/crates/ignore)

Rust paths are relative to `reference/ripgrep/crates/ignore/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `src/lib.rs` | 352 | `Leangrep/Ignore.lean`, `Ignore/IO/Walk.lean` | P1.7, P8.1, P8.5 | done | `Match` and `Error` done (P1.7; `Error.io` holds a message). `PartialErrorBuilder` (an `Array Error`) done (P8.1). `from_walkdir` is `Error.fromWalkdir` in `IO/Walk.lean` (P8.5), so the pure root does not import the walker. `Ignore.api` is at the end of `Ignore/Dir.lean`. |
| `src/gitignore.rs` | 438 | `Leangrep/Ignore/Gitignore.lean`, `Ignore/Api.lean`, `Ignore/IO/Gitignore.lean` | P1.7, P8.1, P8.4, P11.15d, P11.18 | done | `Gitignore`, `GitignoreBuilder` done (P8.1). `add` takes the file's contents (D-005). P8.4: `parse_excludes_file`/`expand_tilde` pure (home passed in); `Gitignore::new`, `global`, `build_global`, `add(path)` (`addPath`) and the git configuration readers in `IO/Gitignore.lean`; `home_dir` is `$HOME` only. `build_global`'s lookups are tested against rg in `core-walk.sh` (P10R.8). P11.15d: the paths of the environment (`HOME`, `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM`) are OS strings (`Os.IO.getEnvOs`), git's configuration files and `core.excludesFile` are read and stat'ed through `Os.IO`, `expand_tilde` takes the lossy text of `$HOME`, and `Gitignore::global` is rooted at `Os.IO.currentDirOs`. |
| `src/pathutil.rs` | 91 | `Leangrep/Ignore/Pathutil.lean` | P8.1 | done | Unix `strip_prefix`, `is_file_name`, `file_name` done, plus the `Path::parent` and `== "."` that gitignore.rs needs. `is_hidden` and `Path::join` are in `Ignore/Dir.lean` (P8.3), on the path. |
| `src/overrides.rs` | 86 | `Leangrep/Ignore/Overrides.lean`, `Ignore/Api.lean` | P1.7, P8.2 | done | `Override.Glob` done (P1.7); `Override`, `OverrideBuilder` (P8.2). `case_insensitive` returns the builder. |
| `src/types.rs` | 344 | `Leangrep/Ignore/Types.lean`, `Ignore/Api.lean` | P1.7, P8.2 | done | `Types.FileTypeDef`, `Types.Glob` done (P1.7); `Types`, `TypesBuilder`, `Selection` (P8.2). Definitions in a `Std.TreeMap`, so `select all` goes in name order (Rust: hash order). |
| `src/default_types.rs` | 322 | `Leangrep/Ignore/DefaultTypes.lean` | P8.2 | done | `DEFAULT_TYPES` as a Lean literal (219 entries), generated once from the Rust file. Its two sortedness tests are in `ignore-types`. |
| `src/dir.rs` | 788 | `Leangrep/Ignore/Dir.lean`, `Ignore/Api.lean`, `Ignore/IO/Dir.lean` | P1.7, P8.3, P8.4, P11.15c, P11.15d, P12.13, P11.18 | in progress | `IgnoreMatch`, `IgnoreOptions` with defaults, `IgnoreBuilder` done (P1.7). Reads through `FileSystem m` (D-005); `IO/Dir.lean` is its `IO` instance. P8.3: `Ignore`, `IgnoreInner` (parent by value), `IgnoreBuilder.new`/`build`, `add_child`, `create_gitignore`, `resolve_git_commondir`, `matched`, `matched_ignore` (absolute-parent half included), `matched_dir_entry`. P8.4: `add_parents`. P12.13 (PR-10): `add_parents` takes and returns `ParentCache` (a `Std.HashMap` by canonical path, dir.rs's `compiled` map; the walk holds it beside `igRoot`). `add_child_with_entries` not ported (performance only). P11.15c: the `FileSystem IO` instance (`Ignore/IO/Dir.lean`) reads, stats and resolves through `Os.IO`. P11.15d: `firstLine` (the `gitdir:` and `commondir` lines of a linked worktree) returns an OS string. |
| `src/walk.rs` | 1,397 | `Leangrep/Ignore/IO/Walk.lean`, `Ignore/IO/Api.lean` | P1.7, P8.5, P11.15c, P11.15d, P11.18 | done | `DirEntry`, `WalkConfig` with defaults and the depth and `standard_filters` setters done (P1.7). P8.5: `build` (with `add_ignore` and the global gitignore of `build_with_cwd`), `Walk.next`, `WalkEventIter`, `skip_entry`, `walkdir_is_dir`, `stdout_handle`/`path_equals` (P10R.2 compared `realPath`s; P12R.4 compares device and inode as Rust's `Handle` does, so a hard link to stdout is skipped: `Os.IO.fileId`, `stdoutStat`), `skip_filesize`, `Ignore.IO.api`. An exit at the root matcher stays there (Rust panics; `min_depth` only). Serial walker only; `WalkParallel` skipped (out of scope). P11.15c: a root's metadata (`walkdirIsDir`, `Walk.next`'s `is_dir`, `build`'s `is_file`) goes through `Os.IO`; `addIgnore` reads through `GitignoreBuilder.addPath`, which opens by `Os.IO.openRead`. `skipFilesize`, `pathEquals`, `stdoutHandle` and the `FileSystem` instance read by bytes too. P11.15d: the working directory `build` falls back to is `Os.IO.currentDirOs`. |
| `tests/` | 236 | `Tests/`, `testdata/ignore/` | P8.1 | done | Both test files ported into suite `gitignore`; their `.gitignore` data files copied to `testdata/ignore/`. |

## walkdir 2.5.0, same-file 1.0.6

Rust paths are relative to `reference/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `walkdir-2.5.0/src/lib.rs` | 532 | `Leangrep/Walkdir.lean` | P8.5, P11.15c, P11.15d, P12R.6a | done | `WalkDir`, `IntoIter` (`next`, `skip_current_dir`, `handle_entry`, `push`, `pop`, `follow`, `check_loop` by `realPath`, D-014). Directories read whole (`Os.IO.readDirEntries`; no `max_open`): sorted at push, unsorted when `next` first needs the entries (`DirList.pending`, P12R.6a), so `skip_current_dir` costs no listing. Sorting by file name only. Not ported: `contents_first`, `same_file_system`, `FilterEntry`. P11.15c: `DirEntry.fromPath` and a root link's `stat` go through `Os.IO`; `push` lists a directory whose path has an escape character through `Os.IO.readDir` (D-030). `checkLoop` resolves by `Os.IO.realPath`, and `push` turns the names of Lean's `readDir` into OS strings. P11.15d: every directory through the shim (Lean's `readDir` is no longer called), the file type from `d_type` and, for `DT_UNKNOWN`, `lstat` with its failure the error of that entry, and `sort_by_file_name` on `Os.cmp`'s byte order. |
| `walkdir-2.5.0/src/dent.rs` | 210 | `Leangrep/Walkdir.lean` | P8.5, P11.15c, P11.15d | done | A listed entry's file type is `d_type` (`from_entry`), `lstat` when that is unknown, whose failure is the entry's own error (`:206-208`); a root's and a followed link's come from `symlinkMetadata`/`metadata` (`from_path`); no `metadata`/`ino`. P11.15c: `from_path` takes its `stat`/`lstat` by bytes (`Os.IO`). |
| `walkdir-2.5.0/src/error.rs` | 126 | `Leangrep/Walkdir.lean` | P8.5 | done | I/O errors hold a message. |
| `walkdir-2.5.0/src/util.rs` | 20 | - | - | skipped | Device numbers; Lean cannot read them (D-014). |
| `walkdir-2.5.0/src/tests/` | 1,059 | `Tests/Walkdir.lean` | P8.5, P11.9b | done | Covered through ignore's `walk.rs` tests in suite `walk` (P8.5). P11.9b: 37 of `recursive.rs`'s 48 tests in suite `walkdir` (201 checks) with `util.rs`'s helpers; no `metadata()` assertion (`DirEntry::metadata` is not ported). The other 11 test options not ported (`max_open`, `contents_first`, `same_file_system`, `filter_entry`, `sort_by`, `follow_root_links(false)`) or Rust traits (D-027); the suite's header lists them. |
| `same-file-1.0.6/src/` | 340 | - | - | skipped | Needs device and inode numbers; replaced by `realPath` comparison (D-014). |

## termcolor 1.4.1, lexopt 0.3.2

Rust paths are relative to `reference/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `termcolor-1.4.1/src/lib.rs` | 1,717 | `Leangrep/Termcolor.lean` | P11.1 | done | `Color` (`fromStr`), `ParseColorError`, `ColorSpec`, `WriteColor`, `NoColor`, `Ansi` (writers over a `ByteArray`), `ColorChoice` (`shouldAttemptColor` takes the values of `TERM` and `NO_COLOR`). Skipped: Windows console, `StandardStream`, `BufferedStandardStream` (stdout is `Cli/Wtr.lean`; their choice between the two writers is the `WriteColor` instance of `Printer.Output`), `BufferWriter` and `Buffer` (parallel search only, D-009; `Buffer` was ported in P11.1 and removed in P11.2, unused), hyperlinks (SCOPE.md), `FromStr for ColorChoice`. |
| `lexopt-0.3.2/src/lib.rs` | 576 | `Leangrep/Lexopt.lean` | P9.1 | done | UTF-8 arguments only (D-008); `from_env`, `raw_args`, `bin_name`, `ValueExt` not ported (rg uses none). |

## core (ripgrep/crates/core)

Rust paths are relative to `reference/ripgrep/crates/core/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `flags/mod.rs` | 129 | `Leangrep/Core/Flags.lean` | P9.2 | done | `trait Flag` is a `structure Flag`; `doc_long` and `completion_type` not ported (D-015, `--generate` skipped). |
| `flags/parse.rs` | 317 | `Leangrep/Core/Flags/Parse.lean` | P9.2, P9.5, P11.11b, P11.12 | done | `Parser`, `FlagMap`, `FlagInfo`, `parse_low_raw`, `lookup`, `ParseResult`, `parse`, `parse_low` (reads the configuration file, P11.11b; ends with `checkSupported`, not in Rust: rejects the skip-tier flags: every later-tier flag is ported). `set_log_levels` sets the message flags and `Logger`'s level; its two `log::debug!` lines. `FlagLookup::Match` is `FlagLookup.«match»` (D-021). `suggest`, `find_similar_names`, `jaccard_index` and `ngrams` (P11.12) come before `Parser`, which calls them; the threshold is compared on the two counts in `Nat` (D-027). Suite `flags-parse`. |
| `flags/lowargs.rs` | 412 | `Leangrep/Core/Flags/LowArgs.lean` | P9.2, P9.3, P11.2, P11.4a, P11.9a, P11.15a, P11.15d | done | All types and `LowArgs` except skip-tier fields; `colors` and `to_termcolor` since P11.2; the separators' `new` since P11.4a; since P11.15a they return an `Except` and fail on a value that is not UTF-8, as Rust's do (`Os.toStr?`, D-008 as amended by A-18). `SortMode::supported` (P11.9a) is in `IO` and reads the metadata of `IO.appPath` as Rust reads `current_exe()`'s; `created` is always "not supported" (no creation time in Lean: D-027, a TESTING.md "Known divergences" row). P11.15d: `SortMode::supported` reads `/proc/self/exe` through `Os.IO.metadata` (the path is a parameter), not the lossy `IO.appPath`. |
| `flags/defs.rs` | 6,549 | `Leangrep/Core/Flags/Defs.lean` | P9.2, P9.3, P11.2 to P11.8b, P11.9a, P11.10, P11.11a, P11.11b, P11.12, P11.13, P11.15a, P11.17 | done | All 104 flags with names, docs and tier (P9.2, P9.3); every core flag's `update` and `convert`; and the `update` of every one of the 51 later-tier flags: `--color`, `--colors` and `-p` (P11.2), `-r` (P11.3), `-b`, `--vimgrep`, `--trim`, `-M`, `-0` and the four separator flags (P11.4a), `--max-columns-preview` (P11.4b), `--crlf`, `--null-data`, `--passthru`, `--stop-on-nonmatch`, `--count-matches`, `--include-zero`, `--no-unicode` and the two size limits with `convert::human_readable_*` (P11.5), `-U` and `--multiline-dotall` (P11.7), `--stats` (P11.8a), `--json` (P11.8b), `-L`, `--max-filesize`, `--sort`, `--sortr` and `--sort-files` (P11.9a), the eleven filter flags `--iglob`, `--glob-case-insensitive`, `--ignore-file`, `--ignore-file-case-insensitive`, `--no-ignore-exclude`, `--no-ignore-files`, `--no-ignore-global`, `--no-require-git`, `--type-add`, `--type-clear` and `--type-list` (P11.10), `-f` (P11.11a), `--no-config`, `--no-messages`, `--no-ignore-messages`, `--line-buffered` and `--block-buffered` (P11.11b), `--debug` and `--trace` (P11.12). No stub is left. Twelve of the 13 skip-tier flags are `supported := false`: 11 have an empty `update`, and `--no-pcre2-unicode` sets `no_unicode` as Rust does (a `defs.rs` test uses it); `--hyperlink-format` (P11.17, A-20) accepts the empty format and `none` and records any other value in `unsupported` itself, the last occurrence winning. `Type` is `type` (not a Lean keyword). Long help text is not ported (D-015). Tests: suite `flags`, which pins the tiers (40 core, 51 later, 13 skip; P11.13). P11.15a: `convert::str` and `convert::string` are `convert.str` and `convert.string` (the text of an OS string, or "value is not valid UTF-8"), called by every flag that calls them in Rust and first by the number and size converters; four skip-tier flags that convert in Rust (`--encoding`, `--engine`, `--generate`, `--pre-glob`) keep an empty `update` and fail the same way after parsing; `test_regexp`'s invalid-UTF-8 block is ported. |
| `flags/hiargs.rs` | 1,075 | `Leangrep/Core/Flags/HiArgs.lean` | P9.4, P11.2, P11.8a, P11.8b, P11.9a, P11.11a, P11.12, P11.13, P11.15a, P11.15c, P11.15d | done | `colors` (`take_color_specs`) in every printer's config, and `stdout` in `IO`, taking colour as `--color` and the environment say (P11.2). `State` carries the stdin probe (tests); `threads` always 1 (D-009); skip-tier fields dropped; builders return configs (`matcherBuilder`, `searcherConfig`, `printer*Config`, `walkBuilder`). `printer_json` (P11.8b); `stats` is `Option Stats` (P11.8a). P11.9a: `sort` is `sortHaystacks` (a field of `HiArgs` is called `sort`), with `sortCollects` (the caller collects the walk when a sort needs it), `pathComponents` and `pathCmp` (Rust's `Path::cmp`, for `--sortr path`; P11.15d: a `Normal` component is compared by its bytes, `Os.cmp`, and `currentDir` is the OS string `Os.IO.currentDirOs`), and the `SortMode::supported` check at the start of `from_low_args`. P11.11a: `Patterns::from_low_args` reads `-f` through `Cli.patternsFromPath` and `patternsFromStdin` (stdin once). P11.12: the `log::debug!` lines of `State::new` (`:954`), `Paths::from_low_args` (`:1092` to `:1130`) and the threads line (`:175`); the other `log::debug!` lines of the file are PCRE2 and hyperlink code (skip tier). `types`, `globs` and `walk_builder` needed nothing for the filter flags of P11.10. `haystack_builder`, `search_worker` added in P9.5. P11.15a: the positional pattern goes through `Os.toStr?` (`pattern given is not valid UTF-8`, `:1002`); paths are OS strings (A-18). P11.15c: `is_one_file` asks `Os.IO.isDir`, and the mtime of `--sort modified` is `Os.IO.metadata`; `pathCmp` is P11.15d. |
| `flags/config.rs` | 81 | `Leangrep/Core/Flags/Config.lean` | P11.11b, P11.12, P11.15a, P11.15c | done | `args`, `parse` (reads the whole file) and `parse_reader` (`parseReader`, pure over the bytes) in P11.11b; a line that is not UTF-8 was an error and left out, Rust's non-Unix branch (D-027); since P11.15a every line is `Os.decode`d and kept, as Rust's Unix branch keeps an `OsString`, and `error` is Rust's Unix test. Its two `log::debug!` lines (`:19`, `:47`) are `Logger.debug` calls (P11.12). Suite `flags-config`. P11.15c: `RIPGREP_CONFIG_PATH` is read by `Os.IO.getEnvOs` (`/proc/self/environ`, `decode`d) and the file is opened with `Os.IO.openRead`. |
| `flags/doc/help.rs` | 203 | `Leangrep/Core/Flags/Doc/Help.lean` | P9.6 | done | Own text (D-015): core flags only, Rust's `-h` column layout; `--help` is the same text (no `doc_long`). |
| `flags/doc/version.rs` | 111 | `Leangrep/Core/Flags/Doc/Version.lean` | P9.6 | done | Own text (D-015): `leangrep 0.1.0 (port of ripgrep 15.2.0)`; no SIMD lines, no PCRE2. |
| `flags/doc/man.rs` | 85 | - | - | skipped | `--generate` (SCOPE.md: skip). |
| `flags/doc/mod.rs` | 26 | - | - | skipped | Module glue. |
| `flags/complete/` | 265 | - | - | skipped | `--generate` (SCOPE.md: skip). |
| `main.rs` | 338 | `Leangrep/Core/Main.lean`, `Main.lean` | P6.5, P9.5, P9.6, P11.2, P11.8a, P11.8b, P11.9a, P11.15a | done | `main` (the root `Main.lean` passes `Os.IO.argsOs`'s arguments, from `/proc/self/cmdline`, to `Core.main`: P11.15a), `run`, `search`, `files`, `types`, `eprint_nothing_searched`, `special`. A printer's `Output` takes colour when the stdout stream does (P11.2). `print_stats` for the text form (P11.8a) and the JSON summary with sorted keys (P11.8b), the sum of each search's `Stats`. `search` and `files` take their haystacks from `Haystacks` (P11.9a), which collects and sorts the walk through `HiArgs.sortHaystacks` when `--sort` or `--sortr` needs it, and streams it otherwise. `search_parallel`, `files_parallel`, `generate` skipped (out of scope). Broken pipe and other stdout write errors as `main.rs` (P10R.4). |
| `search.rs` | 319 | `Leangrep/Core/Search.lean` | P9.4, P9.5, P11.8a, P11.8b, P11.12, P12R.2c, P17.6b | in progress | `PatternMatcher`, `Printer` (standard, summary and JSON), `SearchWorker` (`search`; `search_path`/`search_reader` as one `searchWith`), `SearchResult` (with `stats`, P11.8a). The worker keeps the searcher's line buffer between searches (P10R.3). `searchWith` wraps the printer's sink in `DrainSink`, which writes the output to stdout after every event (P12R.2c). Preprocessor and decompression paths skipped. Its `log::trace!` (`:255`) is `Logger.trace`, behind `Logger.enabled` (P11.12). Planned, P17.6b: the worker keeps the searcher's and the sink's caches from file to file. |
| `haystack.rs` | 92 | `Leangrep/Core/Haystack.lean` | P9.5, P11.12, P11.15c | done | `is_dir`/`is_explicit` in `IO`. Its `log::debug!` (`:70`) is `Logger.debug` (P11.12), without the entry's `metadata`: `DirEntry::metadata` is not ported. P11.15c: `is_dir` asks `Os.IO.isDir`. |
| `messages.rs` | 84 | `Leangrep/Core/Messages.lean` | P9.5 | done | Globals are `IO.Ref`s; macros are functions. |
| `logger.rs` | 53 | `Leangrep/Core/Logger.lean` | P11.12 | done | The level (`log::set_max_level`) as an `IO.Ref`, `debug`, `trace`, `enabled`, and `format`, Rust's line format printed through `eprintln_locked!`; `debugStr` for `{:?}`. P11.18: the level, the installed logger and `debug`/`trace`/`debugStr` moved to the facade `Leangrep/Log/IO.lean` (the `log` crate, PR-5 option A); `Logger.init` (`Logger::init`) installs `log`, and the old names are the facade's. Suite `flags-parse`. |
| the `log` crate's facade (not a ripgrep file) | - | `Leangrep/Log/IO.lean` | P11.18 | done | `log::max_level`, `set_logger`, `log_enabled!`, `debug!`, `trace!`, and `{:?}` of strings. Logged through it: `walk.rs:1998`, `:2011`, `:2014` (`Ignore/IO/Walk.lean`, with `debugMatch` for `{:?}` of a match), `gitignore.rs:409` (`Ignore/IO/Gitignore.lean` and, for `Dir.lean`'s reads, `Ignore/IO/Dir.lean`), `cli/src/lib.rs:209` (`Cli.lean`, now with a real `is_socket`), `searcher/mod.rs:697`, `:702`, `:711` (`Searcher/IO.lean`). Suite `flags-parse`. |
| `std::ffi::OsStr`, `std::env::args_os`, `std::fs` on `OsStr` paths (not a ripgrep file) | - | `Leangrep/Os.lean`, `Leangrep/Os/IO.lean`, `c/leangrep_os.c` | P11.15a, P11.15b, P11.15c, P11.15d, P12R.2a, P12R.2b | done | Not a Rust port: how a byte string that is not UTF-8 travels in a `String` (D-008 as amended by A-18, PR-6 part 2a). P11.15a: `decode`, `encode`, `toStr?` and `argsOs` (the arguments from `/proc/self/cmdline`, the list `main` got when that cannot be read). P11.15b: the C shim and `readDir` (names and file types without following links), `openRead`, `metadata`, `symlinkMetadata` and `realPath` by bytes (D-030); `lakefile.toml` became `lakefile.lean`. P11.15c wired the searcher, the printers and the roots of the walk (D-030). Suite `os`. P11.15c: `getEnvOs` (`var_os`: `/proc/self/environ`, with the pure `Os.environLookup`) and `isDir` (`Path::is_dir`); the callers of the file functions are wired for paths given as arguments (D-030). P11.15d: `readDirEntries` (a name and its file type or the error of finding it: the shim reports kind 4 for `DT_UNKNOWN` and Lean `lstat`s it), `parseDirEntries` and `resolveEntries` (public for the tests), `currentDirOs` (`current_dir`: `/proc/self/cwd` through the shim) and the pure `Os.cmp` (the byte order of OS strings, for `sort_by_file_name` and `Path::cmp`). The shim no longer calls `fstatat`. P12R.2a: `readStdin` (`read(2)` of descriptor 0, the shim's sixth function; `stdinRaw`, switched on by `Cli.sanitizeStandardFds`). P12R.2b: `stdinKind` (`fstat` of descriptor 0: the shim's seventh function). |

## ripgrep integration tests (ripgrep/tests)

Rust paths are relative to `reference/ripgrep/tests/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `misc.rs` | 906 | `testdata/diff/rgtest-misc.sh` | P10.1, P10.2 | done | All 95 accounted for: 84 ported and passing (4 in P11.3, 4 in P11.4a, 4 in P11.5, 10 in P11.9a, 6 in P11.10, the rest in P10.1 and P10.2), 0 waiting, 11 not applicable (`--pre`, `-z`: skip tier); TESTING.md section 5. |
| `feature.rs` | 871 | `testdata/diff/rgtest-feature.sh` | P10.3, P11.13, P11.14b | done | All 82 accounted for: 74 ported and passing (20 in P11.4a, 4 in P11.4b, 8 in P11.5, 5 in P11.7, 4 in P11.8a, 3 in P11.9a, 3 in P11.10, 2 in P11.11a, 2 in P11.11b, 4 in P11.13: `f1138_no_ignore_dot`, `f1414_no_require_git`, `f1420_no_ignore_exclude`, `f1466_no_ignore_files`, which need `--sort path` and a P11.10 flag; 2 in P11.14b: `f1_utf16_auto`, `f1207_auto_encoding`, UTF-16 transcoding), 0 waiting, 8 not applicable; TESTING.md section 5. |
| `regression.rs` | 1,281 | `testdata/diff/rgtest-regression.sh` | P10.4, P10.5, P11.15c, P11.17 | done | All 110 accounted for: 105 ported and passing (2 in P11.2, 3 in P11.3, 1 in P11.4a, 4 in P11.5, 7 in P11.7, 1 in P11.8a, 5 in P11.9a, 3 in P11.10, 6 in P11.11a, 1 in P11.15c: `r210`, 1 in P11.17: `r428_color_context_path`), 0 wait, 5 not applicable; TESTING.md section 5. |
| `binary.rs` | 288 | `testdata/diff/rgtest-binary.sh`, `testdata/rgtest-data/` | P10.6, P11.9a | done | All 29 accounted for: 21 ported and passing (`matching_files_inconsistent_with_count` in P11.9a), 8 not applicable (`--mmap`, D-009); TESTING.md section 5. |
| `multiline.rs` | 92 | `testdata/diff/rgtest-multiline.sh` | P11.7 | done | All 8 ported and passing. |
| `json.rs` | 353 | `testdata/diff/rgtest-json.sh` | P11.8b, P11.15d | done | 8 of 9 ported and passing (10 commands); `notutf8` was ported by P11.15d; `r1412_look_behind_match_missing` runs only with PCRE2. TESTING.md section 5. |
| `hay.rs` | 16 | `testdata/diff/rgtest-*.sh` | P10.1 | done | The `SHERLOCK` text, defined at the top of each case file that needs it. |
| `util.rs` | 358 | `scripts/difftest.sh` | - | done | Its role (set up a directory, run, compare) is played by the difftest script; `scripts/difftest-selftest.sh` tests the harness itself (P12R.1a, P12R.1b). |
| `macros.rs` | 54 | - | - | skipped | Rust macros. |
| `tests.rs` | 10 | - | - | skipped | Module glue. |

## Not ported at all

Rust paths are relative to `reference/`.

| Rust | Code lines | Lean | Task | Status | Notes |
|---|---|---|---|---|---|
| `regex-1.13.0/src/` | 3,357 | - | - | skipped | Public `Regex` API; ripgrep calls regex-automata directly. `testdata/` is used (TESTING.md). |
| `aho-corasick-1.1.4/src/` | 11,449 | - | - | skipped | Only used by fast paths (D-013). Except `packed/rabinkarp.rs` (next row). |
| `aho-corasick-1.1.4/src/packed/rabinkarp.rs` | 168 | `Leangrep/AhoCorasick/Packed/RabinKarp.lean` | P12.11 | done | With the `Patterns` it reads (needles by ID, minimum length). `RabinKarp.new`, `findAt`, `matchAt`, `verify`, `checkBucket`; `newSuffix`, `prefixIds`, `suffixIds` (all matches anchored at either end: globset's prefix and suffix strategies, P12.10b). A `Choice` of `Util/Prefilter.lean` (PR-9, session 145). Not ported: `memory_usage`, the packed searcher's 128-pattern limit. |
| `ripgrep/crates/pcre2/` | 266 | - | - | skipped | PCRE2 (out of scope). |
| `ripgrep/crates/grep/` | 81 | - | - | skipped | Facade crate. |
| `ripgrep/benchsuite/benchsuite` | 1,080 | `scripts/bench.sh` | P12.1, P12.8a | done | Its case shapes (a literal, `-i`, `-w`, a literal suffix, Unicode classes, no literal, alternations; a tree and one big file) on a corpus made from `reference/`, rg against `leangrep` only, in bash; plus the port's own cases and P12.8a's controls (TESTING.md section 6). |
| `regex-test-0.1.1/lib.rs` | 930 | `Tests/RegexSuite.lean`, `scripts/gen-regex-testdata.py` | P3.1 | done | Loading and defaults in Python; decoding, expansion and `TestRunner::test` in Lean. No `which` results (overlapping searches are skipped), no `REGEX_TEST` filter. |

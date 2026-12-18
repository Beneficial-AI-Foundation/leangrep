# DECISIONS

Decisions that bind every session. Three parts:

1. **Given by the user**: fixed. Do not reopen without the user.
2. **Made during planning**: each has a reason. Change one only through part 3.
3. **Proposals and open questions**: where a session writes a proposed change instead of
   silently redesigning (CLAUDE.md rule 4).

## 1. Given by the user (2026-11-17)

- **Goal.** A working Lean 4 executable whose output matches rg's for the in-scope features.
- **No proofs for now.** `partial def` is allowed. Proofs may come in a later phase, mainly for
  the pure core (regex, glob, gitignore), so keep the pure core separate from IO.
  - **Reopened 2026-11-23 (A-24).** The user accepted PR-14: Phase 13 (proofs) is planned in
    PLAN.md. `partial def` stays allowed everywhere a Phase 13 task does not name the definition.
- **FFI policy.** Pure Lean everywhere for now. File and directory IO uses Lean's standard
  library only. Hot primitives (byte search etc.) go behind small interfaces in one dedicated
  module, written in pure Lean. If profiling later shows a primitive is a real bottleneck, it
  may get an `@[extern]` C implementation, provided it keeps the pure-Lean definition as its
  logical body and is differential-tested against it. No `opaque` FFI in the pure core (regex,
  glob, ignore, searcher, printer).
  - **Amended 2026-11-20 (A-18, Q-16 option A).** One module is allowed a small C shim: the OS
    layer `Leangrep/Os/IO.lean` (PLAN.md P11.15b) may declare `@[extern]` functions, and the
    repository gains `c/leangrep_os.c`, so that the I/O modules can list a directory, open,
    `stat`, `lstat` and `realpath` a file by its bytes. This is for names that are not UTF-8,
    which the standard library cannot reach (D-028). It stays outside the pure core (which
    still has no FFI), it is used only by the I/O modules, and a path without such bytes may
    keep going through the standard library. Everything else in this policy stands, and
    building now needs a system C compiler with libc headers (P11.15b records that in
    CLAUDE.md).
- **Out of scope.** PCRE2 (`-P` / `--pcre2`), mmap, SIMD, non-UTF-8 encodings (`--encoding`),
  parallel directory walking (single-threaded walker only), and compressed-file search (`-z`).
  - **Amended 2026-11-24 (A-26, Q-21).** SIMD is allowed for `Memchr.memchr` and its five
    siblings (`memrchr`, `memchr2`, `memrchr2`, `memchr3`, `memrchr3`), as C behind `@[extern]`
    in `Leangrep/Memchr.lean`, on the FFI policy's terms (the Lean body stays the definition,
    differential tests) and on the user's condition that no theorem of `LeangrepProofs` breaks.
    SIMD stays out of scope everywhere else.
  - **Amended 2026-12-04 (A-77, Q-86).** SIMD is also allowed for Teddy (the packed searcher of
    `aho-corasick`), on the same terms: C behind `@[extern]` with a Lean body that stays the
    definition, differential tests, and no theorem of `LeangrepProofs` broken.
- **Correctness before performance.** A slow but correct engine is fine.

## 2. Made during planning (2026-11-17)

### D-001 Port ripgrep 15.2.0, not the master checkout

- Reference: `reference/ripgrep` at tag **15.2.0**, commit
  `e89fff89ac9af12e8d4ce9d5fd07beb408ca730f` (2026-07-15).
- The clone was at master `178cc027e283fd965cb72d0a7395b219eada170c`, 43 commits past the tag.
  Those commits change `globset` and `ignore` (about 2,800 lines, including a new 1,363-line
  `ignore/src/incremental.rs` and changed hidden-file and worktree rules). The installed `rg`,
  which is the oracle for differential tests, is 15.2.0. Source and oracle must be the same
  version, so the checkout was moved to the tag. Confirmed by the user (A-1).

### D-002 Dependency versions

From `Cargo.lock` at tag 15.2.0, sha256 verified against the lockfile by
`scripts/fetch-reference.sh`:

| Crate | Version | In `reference/` as | Why fetched |
|---|---|---|---|
| regex | 1.13.0 | `regex-1.13.0` | requested; also holds `testdata/*.toml` |
| regex-syntax | 0.8.11 | `regex-syntax-0.8.11` | requested |
| regex-automata | 0.4.15 | `regex-automata-0.4.15` | requested |
| memchr | 2.8.3 | `memchr-2.8.3` | requested |
| aho-corasick | 1.1.4 | `aho-corasick-1.1.4` | to judge what can be skipped (all of it, see D-006, D-013) |
| bstr | 1.13.0 | `bstr-1.13.0` | byte-string helpers used by every ripgrep crate |
| walkdir | 2.5.0 | `walkdir-2.5.0` | the walker under `ignore` |
| same-file | 1.0.6 | `same-file-1.0.6` | symlink-loop and stdout-file checks |
| termcolor | 1.4.1 | `termcolor-1.4.1` | the exact ANSI escape sequences |
| lexopt | 0.3.2 | `lexopt-0.3.2` | command-line lexing rules |

Not in ripgrep's lockfile, pinned by hash in the fetch script:

- `regex-test` 0.1.1 (`reference/regex-test-0.1.1`): defines the TOML test format.
- `reference/regex-fowler-1.13.0`: the three `testdata/fowler/*.toml` files from the
  `rust-lang/regex` repository at tag `1.13.0`. The regex crate tarball leaves them out, but
  regex-automata's test suite loads them.

**Amended in session 110 (A-17, D-028).** Three more crates of ripgrep's lockfile join the
list; `scripts/fetch-reference.sh` fetches them from P11.14a on (that task adds them to its
`LOCKED_CRATES`, which verifies each against the lockfile's sha256):

| Crate | Version | In `reference/` as | Why fetched |
|---|---|---|---|
| encoding_rs | 0.8.35 | `encoding_rs-0.8.35` | the UTF-16 decoder rg runs on a file with a UTF-16 BOM (P11.14a) |
| encoding_rs_io | 0.1.7 | `encoding_rs_io-0.1.7` | `DecodeReaderBytes`, the BOM-sniffing reader grep-searcher wraps every input in (P11.14b) |
| cfg-if | 1.0.4 | `cfg-if-1.0.4` | a dependency of encoding_rs, only so `tools/oracle` builds offline |

Master's lockfile has regex 1.13.1, regex-automata 0.4.18 and aho-corasick 1.1.5; those are
not used because of D-001.

**Amended in session 272 (A-45, PLAN.md P20.1).** `reference/lean-regex`, the Lean regex engine
whose proofs Phase 20 follows for structure (pandaman64/lean-regex, Apache-2.0), is pinned by commit,
`b268c97d00d171eef2989c27af9687f93af24f80`; P20.1 adds it to `scripts/fetch-reference.sh`. It is read,
never built: it needs Mathlib (D-020).

### D-003 `reference/` is not committed

`reference/` is gitignored (about 22 MB, and `reference/ripgrep` is its own git repository).
`scripts/fetch-reference.sh` recreates it exactly. Everything the tests need from it is
copied or generated into `testdata/` and committed, so `lake build` and `lake test` work
without `reference/`.

### D-004 Toolchain: Lean 4.35.0, no external packages

- `lean-toolchain` pins `leanprover/lean4:v4.35.0`, the newest stable release installed.
  elan's default here is `v4.29.0-rc1`; a release candidate is a poor pin for a long project,
  and newer releases have more of the standard library this port needs (`ByteSlice`,
  `Std.HashMap`, `Std.TreeMap`). Confirmed by the user (A-2).
- No Lake dependencies. Core Lean plus the bundled `Std` only. Mathlib, CsLib and Batteries
  were evaluated and rejected for the port itself (D-020). Adding a dependency needs a
  proposal in part 3.
- Changing the toolchain is a proposal too: it can change behaviour and build times.
- Commit `376f82f` (2026-12-03) moved the pin to `v4.35.0-rc3`, the toolchain VeriLib's builders pinned;
  the user moved it to `v4.35.0` on 2026-12-08 and then back to `v4.35.0-rc3` on `main`, the bump kept on the
  branch `toolchain/v4.35.0` (A-86).

### D-005 Layout: one library, modules mirror the Rust crates, IO fenced by path

- One Lake library `Leangrep`; one module tree per Rust crate (table in CLAUDE.md).
- Inside a crate's tree, files mirror the Rust files (`regex-syntax/src/hir/translate.rs`
  becomes `Leangrep/RegexSyntax/Hir/Translate.lean`). PORT_MAP.md is the full mapping.
- **A matcher's cache is a value its caller holds** (session 149, PR-12 option A, A-22).
  Rust's `meta::Regex` keeps its caches in a pool inside the regex; the pure core has no
  such cell. The `Matcher` class gets a cache type, its searching methods take the cache
  and return it, and the searcher, the printers' sinks and the search worker keep it
  between calls and between files, as they keep the line buffer (PLAN.md P17.6a, P17.6b).
- **Pure core vs IO.** A module may mention `IO` only if it is under `Leangrep/Core/`,
  `Leangrep/Cli/`, `Leangrep/Walkdir*`, or is named `IO.lean` or sits under an `IO/`
  directory. Everything else is the pure core. `scripts/lint.sh` enforces this. Reason: the
  user wants the pure core separable for later proofs, and a path rule is checkable by grep.
  The library root `Leangrep.lean` is exempt: it only imports every module, the IO ones
  included (session 6, when the first IO module appeared).
- Rust code that is generic over `io::Read` / `io::Write` (searcher, printer) becomes Lean
  code generic over a monad, or code that fills a byte buffer. The exact shapes are fixed by
  the Phase 1 signature tasks (PLAN.md P1.6), as follows (session 5).
  - **Reader.** `class Searcher.Reader R m` (`Searcher/Api.lean`) with
    `read : R → Nat → m (Except String (ByteArray × R))`: at most `n` bytes, none at the end
    of the input. The reader value is threaded through the search like `&mut R`. The I/O layer
    (P5.7) wraps a file handle in `IO`; tests use an in-memory reader in a pure monad.
  - **Sink.** `class Searcher.Sink S m [Monad m]` (`Searcher/Sink.lean`). Each method takes
    the sink value and returns its new value (Rust's `&mut self`) inside the searcher's monad:
    `matched : S → Searcher → SinkMatch → m (Except SinkError (Bool × S))`. The search returns
    the sink's final value. Pure sinks (the printers) are instances for every monad, so they
    run unchanged under a reader in `IO`.
  - **Errors.** `SinkError` is `String`, the message. Rust's `SinkError` trait and the
    associated `Error` type are dropped: both impls ripgrep uses (`io::Error`,
    `Box<dyn Error>`) carry only a message here, and D-015 compares no message text. Rust's
    semantics are kept: `false` from a sink stops the search and `finish` is still called; an
    error from a sink, the reader, the matcher (through `ToString`) or the configuration check
    stops the search at once, `finish` is not called, and the search returns the error.
  - **Output.** A printer owns a `Printer.Output` (a byte buffer, termcolor's
    `NoColor<Vec<u8>>`); its sinks append to it, and after each search the I/O layer takes the
    bytes (`takeOutput`) and writes them to stdout. Since P12R.2c (session 137) the I/O layer
    wraps the printer's sink in `Core.DrainSink`, which takes and writes the output after every
    event (`begin`, `matched`, `context`, `contextBreak`, `binaryData`, `finish`), as Rust's
    printer writes into stdout as it goes; nothing in the pure core changed. A write error is
    an `IO` error thrown from inside the search; the printer's counts for that file are lost
    (Rust keeps them).
  - **Colour** (session 77, P11.2). Rust's printers are generic over a `WriteColor` writer,
    and rg gives them its stdout stream, which is termcolor's `Ansi` or `NoColor` writer
    around stdout. Here the two halves are apart: `Printer.Output` has a field `ansi`, and
    its `WriteColor` instance writes a colour setting into the bytes as an escape sequence
    when it is set and drops it when not. `Cli.StandardStream` decides once, as termcolor
    does (`--color`, then `TERM` and `NO_COLOR` for `auto`), and `Core/Main.lean` builds
    each printer's `Output` with the stream's answer. `takeOutput` keeps the field.
  - **Line buffer** (session 68, P10R.3). Rust's `Searcher` owns one `LineBuffer` and every
    `search_reader` reuses it; `clear` keeps the size it grew to, which changes how much the
    next search reads at once and so what binary detection sees. A Lean `Searcher` stays its
    configuration (every sink call receives it), so the buffer is a parameter:
    `searchReaderWith` (and `searchPath`, `searchFile`) take the line buffer and return it
    with the sink, and `Core.SearchWorker` keeps it between searches. `Api.searchReader` is
    unchanged: `searchReaderWith` on a new buffer.
  - **Module split.** Rust's `sink.rs` and `searcher/mod.rs` import each other. In Lean the
    types the sink sees (`Config`, `BinaryDetection`, `ConfigError`, `Searcher`) are in
    `Searcher/Searcher.lean`, which `Sink.lean` imports, and the search entry points (P5.7)
    go in the crate root `Leangrep/Searcher.lean`, after the search loop.
  - **Clock** (session 96, PR-4, A-15). Rust's sinks read `Instant::now()` in `begin` and
    `finish`, and the JSON sink prints the elapsed time from `finish`. Pure code reads the
    time through `class MonadClock m` (`monoNanosNow : m Nat`, in `Printer/Stats.lean`), so
    the printers' sinks are instances for every monad with a clock: `sinkImpl` asks for
    `[MonadClock m]`. The `IO` instance is in `Printer/IO.lean`; an `Id` instance returns 0
    for tests that do not look at times (PLAN.md P11.8a).
  - **Ignore files** (session 6, P1.7). A gitignore builder's `add` takes the file's contents;
    its caller reads the file. The directory matcher (dir.rs) also probes for `.git` and
    `.jj`, follows worktree `gitdir:` files and canonicalises paths, so its `add_child` and
    `add_parents` are generic over a monad with `class Ignore.FileSystem m` (`readFile`,
    `fileKind`, `canonicalize`), like `Reader`: Rust's logic stays in the pure
    `Ignore/Dir.lean`, and `Ignore/IO/Dir.lean` is the `IO` instance. The global gitignore
    (git configuration and environment variables) is read by the I/O layer and handed to the
    pure matcher already built (`IgnoreBuilder.gitGlobal`). The walker (`Ignore/IO/Api.lean`)
    is an iterator value whose `next` runs in `IO`.

### D-006 Regex engine: Thompson NFA + PikeVM first; no DFAs

- Port the Thompson NFA compiler and the **PikeVM** first. `meta::Regex` is ported as a thin
  facade that always runs the PikeVM.
- Reason: the PikeVM is the only engine that supports everything: all look-around
  assertions including Unicode word boundaries, captures, multiple patterns, anchored and
  earliest searches, any haystack length. `meta`'s other engines are fast paths in front of
  it: when one gives up, `search_nofail` ends at the PikeVM
  (`regex-automata/src/meta/strategy.rs`).
- **Corrected in session 72 (P10R.7).** This reason used to claim that every `meta` strategy
  returns the same results as the PikeVM, "verified" from those fallbacks. A fallback only
  runs when a fast path gives up, and the claim is false in two ways. Both are known
  divergences (TESTING.md), accepted until Phase 12:
  - `ReverseSuffix` returns its own match without consulting the core engines, and that
    match is not always the leftmost-first one (D-022).
  - `Core::new` (`strategy.rs:493-535`) builds a reverse NFA for the lazy DFA under the same
    `nfa_size_limit`. For Unicode classes it is bigger than the forward NFA (no shrinking,
    `Utf8SuffixMap`), so rg rejects `\pL{2448}` to `\pL{5663}` as too big and the port, which
    builds only the forward NFA, compiles them. The forward limits agree exactly (5664).
    **Ended in session 82 (P14.2):** `Core::new` builds the reverse NFA too, and both
    commands are in `testdata/diff/core-edge.sh`.
- **Skip:** dense DFA, sparse DFA, lazy DFA (`hybrid`), one-pass DFA, the reverse-suffix,
  reverse-inner and reverse-anchored strategies, and the reverse NFA they need. Together that
  is about 14,000 of regex-automata's 28,000 code lines, and all of it is optimisation.
- **Later, only for speed (PLAN.md Phase 12):** the bounded backtracker (about 600 lines,
  faster on short haystacks, needs the PikeVM as its fallback anyway), literal prefilters, and
  inner-literal line skipping. A lazy DFA is the realistic route to good throughput but is a
  large port; decide after profiling.
- **Amended in session 80 (A-12, D-024).** The user asked for part of the skip list: the
  reverse NFA (PLAN.md Phase 14), the search of a sparse DFA (Phase 15) and the dense DFA
  with determinization and minimization (Phase 16). What this decision still says after
  that: `meta` runs the PikeVM for every search, so D-022 and the leftmost-first results
  stand; the lazy DFA, the one-pass DFA and the three reverse strategies stay skipped. What
  changes for `meta`: it builds the reverse NFA under the size limit as Rust does (P14.2),
  which ends the `\pL{2448}` divergence of the second bullet above when that task is done.
- **Amended in session 125 (P12.5).** `meta` has two strategies: `Pre`, which answers a
  search with a prefilter alone (memchr, memchr2, memchr3, memmem or a byte set) when the
  prefix literals are the whole regex (Rust's `Pre::from_prefixes` conditions), and `Core`,
  the PikeVM, now given a prefilter from the prefix literals that it runs while no thread is
  alive. Both return the PikeVM's results: `Pre` only applies to one needle or to single
  bytes, where the leftmost literal is the leftmost-first match (`automata-prefilter`
  compares them). `Pre::from_alternation_literals`, Teddy and Aho-Corasick stay skipped
  (D-013), so several longer needles get no prefilter.
- **Amended in session 149 (A-21, D-031; PLAN.md Phase 17).** The lazy DFA leaves the skip
  list: `hybrid/` is ported and `Core` tries it before the PikeVM, which stays the engine that
  cannot fail (a quit byte or a cache that gives up sends the search to it). The results
  are still the leftmost-first ones, so D-022 stands. Still skipped: the one-pass DFA, the
  bounded backtracker, the dense DFA inside `meta`, the three reverse strategies. This holds
  from P17.5 on; until then `meta` runs as session 125 left it.
- **What `meta` runs, since P17.5 (session 156).** `meta` has `Pre` and `Core`, as above. `Core`
  holds the PikeVM and a lazy DFA (`Hybrid.Regex`), built from `Core`'s own forward and reverse NFAs
  with the configuration of `wrappers.rs:558-587` (the regex's match kind, `Core`'s prefilter, a
  start state for each pattern, the Unicode word boundary heuristic, 3 clears and 10 bytes per state,
  the capacity of `hybrid_cache_capacity`; the reverse DFA with `MatchKind.all`, no prefilter and
  start states not specialised). It is not built when `hybrid` is off or a capacity below the larger
  of the two NFAs' minima makes the build fail (rg's `Core::new` skips it when a dense DFA was built:
  the port has none, D-031). `search`, `search_half`, `is_match` and `search_slots` try it first; on
  a quit (a Unicode word boundary and a byte from 0x80) or a give-up (the cache cleared 3 times and
  under 10 bytes per state) the PikeVM answers on the original input and the cache the lazy DFA
  left, and `search_slots` runs the capture search on the match's span, anchored to its pattern.
  Each `Meta.Cache` holds the lazy DFA's cache, one for the forward and one for the reverse DFA,
  and the caches a `Matcher` keeps (A-22) therefore keep them too. **The capacity is per lazy DFA
  cache** (SCOPE.md). The regexes of globset are built with `hybrid` off: its searches run on a new
  cache for each path, and a lazy DFA built from scratch for each path was 7.6 times slower than the
  PikeVM on `walk_ignore_rules` (a difference from rg, whose globset keeps the caches in the regex's
  pool; PROGRESS.md session 156). The results are the leftmost-first ones, as before: D-022 and the
  skip lists of the regex suite are unchanged.

### D-007 Unicode tables are embedded text, not Lean literals

- regex-syntax's Unicode tables are about 33,000 lines of range literals. Measured on
  v4.35.0: an `Array (UInt32 × UInt32)` literal with 800 entries compiles; one with 4,000
  entries fails with "maximum recursion depth has been reached".
- So tables are generated by a script from `regex-syntax/src/unicode_tables/*.rs` into
  compact text files, embedded with `include_str`, and decoded on first use. The decode
  functions are ordinary pure Lean, so nothing is hidden from a later proof.
- Measured: `include_str` of a 4,000-range table plus a decode compiles and runs fine.

### D-008 Bytes and strings

- Haystacks, file contents and printer output are `ByteArray` (with offsets, or `ByteSlice`).
  They are not assumed to be UTF-8, exactly as in ripgrep.
- Patterns and command-line arguments are `String`.
- ~~**Known divergence:** file names and arguments that are not valid UTF-8 are unsupported.~~
  Measured: `System.FilePath.readDir` returns such a name with U+FFFD in place of the bad
  bytes, and the file can then not be opened. rg handles them. Accepted by the user for now;
  to be added after the first usable executable (A-8; SCOPE.md later tier; PLAN.md P11.15).
  **Ended by P11.15a to P11.15d** (sessions 113 to 116; see the amendment below): the port
  handles such arguments, paths and names, and no divergence for them is left.
- **Session 110:** PR-6 proposes how (asked as Q-16): bytes from `/proc/self/cmdline` for
  arguments, a C shim (or subprocesses) for listing and opening, and an escape that carries
  such bytes inside `String` paths.
- **Amended 2026-11-20 (A-18, PR-6 accepted: option A, part 2a).** Arguments, configuration
  lines and (from P11.15b on) paths and file names are *OS strings*: `Os.decode` of their raw
  bytes, a `String` in which every byte that is not part of a valid UTF-8 sequence is the
  character U+10FF00 + the byte (so U+10FF80 to U+10FFFF; a valid scalar value in that range is
  escaped too, byte by byte). `Os.encode` is the inverse, so `encode (decode b) = b` for every
  byte string; a valid name without those 128 code points is its own `String`, so the standard
  library still serves it; and `encode` distributes over `++`. Where Rust takes the bytes of an
  `OsStr` the port calls `encode`, and where Rust calls `to_str` or `into_string` it calls
  `Os.toStr?`, which returns the text (not the OS string: U+10FFFF is four characters in the
  one and one in the other). `Leangrep/Os.lean` has the module header with the three
  properties. No `Api.lean` changes. Haystacks, file contents and output stay `ByteArray`,
  as the first bullet says.
  - **Done by P11.15a (arguments):** `main` passes `Os.IO.argsOs` (the arguments of
    `/proc/self/cmdline`, Linux only, D-014) to `Core.main`; flag values, positional patterns and
    the separators are checked where Rust checks them (`convert::str`, `convert::string`,
    `hiargs.rs:1002`, `lowargs.rs`); a configuration line is kept as an argument. Paths given
    as arguments keep their escapes and still fail to open.
  - **Done by P11.15c (paths given as arguments):** a file or directory whose name is not UTF-8,
    given as a path, is searched (`searchPath`), walked as a root, read as `-f`, `--ignore-file`
    or `RIPGREP_CONFIG_PATH` (read by `Os.IO.getEnvOs` from `/proc/self/environ`), and printed:
    `PrinterPath.new` writes `Os.encode path` and `Data.ofPath` is `text` when those bytes are
    UTF-8 and `bytes` when not (rgtest `r210`). The callers use `Os.IO`; see D-030.
  - **Done by P11.15d (names read from directories):** `Walkdir.push` lists every directory with
    `Os.IO.readDirEntries` (the shim: names as bytes, the file type from `d_type`), so a name that
    is not UTF-8 is found, printed, matched by globs and ignore files, `-L`'s loop check and
    `--max-filesize`, and sorted on its bytes: `sort_by_file_name` and `--sortr path`'s `pathCmp`
    compare with `Os.cmp`, the order of the bytes (`String`'s order differs once an escape is
    involved: the escape of 0x80 is above `é` as a character and below it as a byte). rgtest
    `notutf8` passes. Also OS strings from P11.15d on: the working directory (`Os.IO.currentDirOs`, from
    `/proc/self/cwd` through the shim, not the lossy `IO.currentDir`), `HOME`, `XDG_CONFIG_HOME`,
    `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM` (`getEnvOs`) and the files they name; `expand_tilde`
    takes the lossy text of `$HOME` as Rust does. **No known divergence for names is left.**

### D-009 The port behaves like `rg -j1 --no-mmap`

- Single-threaded walking and no mmap are user decisions. `scripts/difftest.sh` therefore
  prepends `-j1 --no-mmap` to every command line for both binaries.
- Reason for `-j1`: with more threads rg prints files in a nondeterministic order.
- Reason for `--no-mmap`: with mmap, rg detects binary files differently (it checks the first
  64 KB and then only the lines it reports; see `SliceByLine::run` in
  `searcher/src/searcher/glue.rs`), so output can differ from the buffered reader path that
  the CLI will use. By default rg uses mmap when given at most 10 paths that are all files
  (`hiargs.rs`).
- Consequence: `-j/--threads` and `--mmap/--no-mmap` are core-tier flags that are accepted and
  ignored.
- So an explicit `--mmap` searches with the buffered reader and its binary detection, and
  can print something else than rg does: 5 of the 8 `mmap_*` tests of `tests/binary.rs`
  differ (TESTING.md "Known divergences"; session 72).

### D-010 The oracle is rg 15.2.0

`scripts/difftest.sh` refuses to run against any other rg version. If the system rg is
upgraded, build the pinned one (command in TESTING.md) and set `RG`.

### D-011 Regex test data: TOML converted to JSON, JSON committed

Lean's standard library has no TOML parser. `scripts/gen-regex-testdata.py` (Python
`tomllib`) converts the TOML files to normalized JSON in `testdata/regex/`, applying the
`regex-test` crate's defaults and unescaping, so the Lean runner only decodes plain fields.
The JSON is committed (D-003).

### D-012 Golden data from a small Rust helper for the pure core

For layers with no end-to-end test yet (regex parser, HIR translator, glob to regex,
gitignore matching), a small Rust program under `tools/oracle/` links the reference crates by
path and dumps their results for a corpus of inputs. The dumps are committed under
`testdata/golden/` and the Lean tests compare against them. Verified during planning: such a
helper builds offline in under two seconds against `reference/regex-syntax-0.8.11`, and
`Hir`'s `Display` output spells out every class range, so it also checks the Unicode tables
and case folding. Details in TESTING.md. Reason: porting thousands of lines of Rust unit
tests that build ASTs by hand costs far more than comparing printed forms.

### D-013 Semantics first, strategies later

Where Rust has a general path plus fast paths with the same results, port the general path
first and leave the fast paths to Phase 12. This applies to: `meta` strategies (D-006; one
of them, `ReverseSuffix`, turned out not to have the same results, D-022),
`globset`'s match strategies (literal, basename, extension, prefix, suffix; port the regex
strategy only), Aho-Corasick (used only by those fast paths, so the whole crate is skipped),
`grep-regex`'s inner-literal extraction, and `memmem` (naive search first).
- **Amended in session 125 (P12.5).** `meta`'s `Pre` strategy and the PikeVM's prefilter are
  ported (D-006's amendment). Aho-Corasick and Teddy are still skipped, so the prefilter
  choice skips them and the byte set is enabled on its own (`Util/Prefilter.lean`).
- **Amended in session 126 (P12.6).** grep-regex's inner literals are ported
  (`GrepRegex/Literal.lean`). `InnerLiterals::new` skips a regex that `is_accelerated`; without
  Teddy that is false for several needles longer than a byte, so the port also extracts for
  shapes rg leaves to the regex engine (`-i foo`). Candidates are confirmed, so output is the
  same; PROGRESS.md session 126 has the on/off timings, taken on one build with
  `LEANGREP_NO_INNER_LITERALS=1` (a benchmarking switch, TESTING.md section 6).
- **Amended in session 127 (P12.7).** `memmem` is memchr's portable path: Two-Way behind
  the scalar packed-pair prefilter (`Leangrep/Memchr.lean`); the naive search stays as the
  oracle of suite `memchr` (`findNaive`, `rfindNaive`). Rabin-Karp, Shift-Or and the SIMD
  searchers are skipped (same answers). `Memchr` imports `RegexSyntax/Rank.lean` for the rank
  table, which memchr's `default_rank.rs` duplicates byte for byte.
- **Amended in session 144 (P12.10a).** `globset`'s strategies are ported (`Strategy` in
  `Globset.lean`; `MatchStrategy` and the extraction methods in `Globset/Glob.lean`). Two
  differences, same matching sets: the prefix and suffix strategies loop over their literals
  (Rust: Aho-Corasick; P12.10b), and the regex strategy keeps one regex per glob (Rust: one
  multi-pattern regex with `which_overlapping_matches`; the port's PikeVM has no overlapping
  search). The `matches_all` quirks of Rust's strategies (a `**/foo/bar` glob is in the literal
  and suffix maps, so `matches_all` needs both) are kept.
- **Amended in session 145 (P12.11, PR-9 option A, A-20).** aho-corasick's packed Rabin-Karp is
  ported (`Leangrep/AhoCorasick/Packed/RabinKarp.lean`, the only module of that crate) and is a
  `Choice` of `Util/Prefilter.lean`, after the byte set: several needles with one longer than a
  byte now get a prefilter, and `Pre` when the prefixes are exact. Same spans as Teddy and
  Aho-Corasick (leftmost-first over the needles in order, also for `MatchKind.all`, as
  `Teddy::new` does). `isFast` is false (rg's Teddy: true with every needle 3 bytes or more), so
  `isAccelerated` differs from rg for those shapes and grep-regex still extracts inner literals
  for them (session 126). Teddy, Aho-Corasick's automata and `from_alternation_literals` stay
  skipped.
- **Amended in session 146 (P12.10b).** `globset`'s prefix and suffix strategies run on the packed
  Rabin-Karp (`RabinKarp.prefixIds`, `suffixIds`, from `new`/`newSuffix`): every needle that starts
  at 0 (ends at the end) of the path, which is what Aho-Corasick's overlapping iteration gives
  Rust; the set of indices is the same. Under gitignore's `literal_separator` (also `-g`, and
  type globs) only suffixes of the `**/a/b` shape reach these strategies: gitignore turns `a/**`
  into `a/**/*`, so no rg glob is a prefix. The regex strategy still runs one regex per glob.
- **Amended in session 167 (P13.8, A-24).** `Choice.rabinKarp` no longer runs the rolling scan alone:
  it holds the skip table (`RabinKarp.Skip`) beside the searcher, and `Choice.find` runs the skip scan
  (`RabinKarp.findAtSkip`: a byte-set scan at one offset of the needles, then the packed search's
  verification), which `findAtSkip_eq` (P13.7, `LeangrepProofs`) proves equal to `findAt`. The rolling
  scan runs for more than 64 needles (`Skip.new` is `none`), and `matchAt` always. Same spans, so no
  decision above changes; `isFast` is still false. The skip scan is not Rust's (Rust uses Teddy).

- **Amended in session 220 (A-29, PR-20).** The user chose to port Aho-Corasick: the automata rg's
  regex engine uses (`util/prefilter/aho_corasick.rs`, `Pre::from_alternation_literals`), as the last
  step of PLAN.md Phase 18 (P18.6), which the user plans before it is implemented. Until that step
  is merged everything above stands: the automata and `from_alternation_literals` are skipped.
- **Planned in session 242 (A-37, PLAN.md P18.6).** Which automata: the noncontiguous NFA and the
  DFA, leftmost-first and unanchored; not the contiguous NFA (Q-40, PR-27). Where: `Choice.new`
  above 64 needles (P18.6h) and `Pre::from_alternation_literals` (P18.6i). Those two tasks write
  the amendments here when their gates hold; until the step is merged everything above stands.
- **Amended in session 252 (P18.6h, A-29, A-37, A-38).** Aho-Corasick is ported and used for more than 64
  needles that have no skip table: `Choice.new`'s last branch (`rabinKarpNew`, `Leangrep/RegexAutomata/Util/Prefilter.lean`)
  builds the packed Rabin-Karp once, keeps `.rabinKarp rk (some table)` for at most 64 needles, and otherwise calls
  `Choice.fromRabinKarp`: the DFA up to 500 needles within the entry budget (4,000,000 entries), the noncontiguous NFA
  otherwise, where rg builds the contiguous NFA above 500 needles, which is not ported (Q-40); the rolling scan
  (`.rabinKarp rk none`) above the byte budget (1,048,576 needle bytes). `find` is proved equal to the rolling scan it
  replaces (`Choice.find_ahoCorasick_eq_rabinKarp`, from `Choice.new_eq_ahoCorasick` and
  `Choice.fromRabinKarp_eq_rolling`), `prefix` is the packed Rabin-Karp's `matchAt` (`Choice.prefix_ahoCorasick_eq_rabinKarp`),
  and `isFast` stays false. Teddy stays skipped. `Pre::from_alternation_literals` is still skipped (P18.6i).
- **Amended in session 253 (P18.6i).** `Pre::from_alternation_literals` and `meta/literal.rs` are ported
  (`Meta/Strategy.lean`), on the noncontiguous NFA where rg searches the contiguous one. Above the byte budget the
  pattern is `Core` (P18.6i2, A-39).

### D-014 Linux only, and the heuristics forced by the standard library

*Amended by A-40 (2026-11-27, session 256): macOS is a target. "Linux only", here and wherever a file cites this decision, is the state of
the code and the tests until the tasks of that answer land; Q-42 asks what the target covers.*

*Amended by A-97 (2026-12-15, session 496): Windows x86-64 is a target too, with a shim of its own; what is ported
for it and what is not is listed there.*

Lean's `IO.FS.Metadata` has no device or inode number and its `FileType` has only `dir`,
`file`, `symlink`, `other`. Measured on Linux with v4.35.0:

- **Is stdin readable?** *Replaced by P12R.2b (session 136): `fstat` of descriptor 0 through the
  shim (D-030).* (rg searches stdin instead of `./` when stdin is a file, FIFO or socket.) `metadata "/dev/stdin"` gives `file` for a file and `other` for both a pipe and
  `/dev/null`. `IO.FS.realPath "/dev/stdin"` fails for a pipe and returns `/dev/null` for
  `/dev/null`. Rule: readable if `file`, or if `other` and `realPath` fails.
- **Is this file our own stdout?** *Replaced by P12R.4 (session 140): the shim's `fd_stat` of descriptor 1 gives device and inode, compared as Rust's `Handle` does (D-030); a hard link to the file is skipped.* (rg skips it.) Was: compare `realPath "/proc/self/fd/1"` with
  the candidate's `realPath`.
- **Symlink loops** (`-L`): compare `realPath` of a directory with those of its ancestors,
  instead of walkdir's device and inode comparison.

A fourth, found in session 71 (P10R.6):

- **Closed standard descriptors.** Rust's runtime polls descriptors 0 to 2 before `main` and
  opens `/dev/null` on each that is closed (`sanitize_standard_fds`), so `rg foo <&-`
  searches `./` and `rg foo - <&-` reads an empty input. Lean has no code before its runtime
  and no `dup2`. Measured on v4.35.0: when a standard descriptor is closed, the runtime's
  libuv handles take it before `main` (descriptor 0 becomes the epoll handle, 1 an io_uring
  handle), and reading or writing it fails with `EINVAL`. Those handles are close-on-exec,
  which an inherited descriptor cannot be, and `/proc/self/fdinfo/<fd>` shows the flag
  (`flags:` in octal, `O_CLOEXEC` is `0o2000000`): `02000002` for the closed case, `00` for a
  pipe, `02` for a socket, `0100000` for a file or `/dev/null`. Rule
  (`Cli.closedAtStart`): a standard descriptor was closed at startup if its `fdinfo` has the
  flag or cannot be read. `Cli.sanitizeStandardFds`, first in `main`, then replaces the
  stream (`IO.setStdin`, `setStdout`, `setStderr`) with one on `/dev/null`, and
  `isReadableStdin` is false. This rests on the runtime taking the descriptor before `main`;
  check it again when the toolchain changes. *Amended by A-102 (2026-12-17): the flag is read with
  `fcntl(F_GETFD)`, not from `fdinfo`, whose `flags:` line some terminals' inherited descriptors
  also show.*

All four are Linux-specific. Windows-only code paths in ripgrep are skipped. macOS is not a
target. An exact port would need `fstat` through FFI, which the FFI policy rules out for now.
Linux-only is confirmed by the user for now (A-7).

### D-015 What "output matches" means

stdout must match byte for byte and the exit code must match. For stderr, only "wrote
something" versus "wrote nothing" must match; the message text is not compared, because Lean's
IO error strings differ from Rust's. `--help` and `--version` print our own text.
Confirmed by the user, explicitly including the `--version` text (A-3).

### D-016 Extra lint rules

`scripts/lint.sh` also rejects `@[implemented_by]` and `unsafe` in the pure core. Reason: they
replace a definition with code that is not checked against it, the same problem the FFI
policy has with `opaque`. A panic must carry a trailing `-- unreachable: <why>` comment, which
is how lint tells a real invariant from a placeholder.

### D-017 Byte-order marks

rg strips a UTF-8 BOM and, by default and without `--encoding`, transcodes files that start
with a UTF-16 BOM. Both are done. Stripping the UTF-8 BOM was in scope from the start (core);
UTF-16 transcoding was left out of the first version (A-4) and is ported by P11.14a and
P11.14b: a file or stdin that starts with a UTF-16LE or UTF-16BE BOM is read as UTF-8, the
line numbers, byte offsets, counts and binary detection are those of the UTF-8 text, and a
file of UTF-16 without a BOM is not transcoded and stays binary, as in rg (D-028, D-029).
`--encoding` itself stays out of scope.
- **Rewritten in session 112 (P11.14b).** It said UTF-16 files were seen as binary. They are
  transcoded now, by `Leangrep.EncodingRsIo` over `Leangrep.EncodingRs`; none of the four
  rgtests that waited for it needs `--encoding` (`f1_utf16_auto` and `f1207_auto_encoding` are
  ported; `r210` and `notutf8` are P11.15).

### D-018 Test layout

- Lean test code lives in `Tests/` and builds into one driver, `leangrep_test`, run by
  `lake test`. Test data lives in `testdata/` (not `tests/`, which would collide with `Tests/`
  on case-insensitive file systems).
- A skipped test is never a pass. PLAN.md "done when" lines say how many skips may remain.

### D-019 Sessions commit directly to `main`

Decided by the user (A-5). Sessions commit to `main`. They do not push and do not create
branches. The user will say when to start branching. (The planning commits were first made on
a branch named `planning`, which was renamed to `main` after this answer.)
- **Amended in session 102 (A-16).** The user's request for P11.9 to P11.13 says implementer
  agents will run them in separate git worktrees that branch from the committed `main`. In
  such a run an implementer commits on the branch of its worktree (it still does not push or
  make other branches), and the coordinator merges into `main`; PLAN.md "Parallelism" says
  how. A session outside such a run still commits directly to `main`.

- **Amended in session 220 (A-29, PR-20).** Each of the steps P18.2 to P18.6 of PLAN.md Phase 18 is
  built in its own git worktree on its own branch, cut from the committed `main`, and is merged into
  `main` only when its benchmark table shows a target case faster and no case slower (Phase 18
  rules 4 to 6); otherwise nothing of it is merged and the branch is kept. Still no push. P18.1 and
  every session outside those steps commit directly to `main`.

### D-020 No Mathlib, CsLib or Batteries in the port

The user asked whether importing CsLib or Mathlib would make the port easier, and wanted to
know whether they would really be used or would be dead imports. Both were read at the tag
matching our toolchain (`v4.35.0`; CsLib requires Mathlib at that tag), plus Batteries at the
revision Mathlib pins.

**What they contain that touches this project**

- Mathlib, `Mathlib/Computability/`: `Language α` is `Set (List α)`.
  `RegularExpression α` has six constructors (`zero`, `epsilon`, `char`, `plus`, `comp`,
  `star`) and a computable `rmatch` that uses Brzozowski derivatives over a `List α` and
  answers yes or no for the whole list. `NFA` and `εNFA` have `Set`-valued transitions; `DFA`
  has a transition function. There are no character classes, captures, anchors, leftmost-first
  semantics, or searching within a haystack.
- CsLib, `Cslib/Computability/Automata` and `Languages` (about 5,100 lines): automata as
  transition relations (`State → Symbol → State → Prop`) with `Set`s of start and accept
  states; Büchi and Muller acceptance; two-way automata; and closure theorems for regular
  languages, built on Mathlib's `Language` and `RegularExpression`. These are theorems about
  automata, not automata to run.
- Neither has byte-string code (`ByteArray` does not occur anywhere in Mathlib), UTF-8
  decoding, Unicode property tables or case folding, globs, gitignore rules, path handling or
  directory walking.
- Batteries is where the runnable utilities are: a KMP matcher over `Std.Stream`
  (`Batteries/Data/Array/Match.lean`), heaps, `RBMap`, a few `ByteArray` helpers, ASCII
  casing. KMP would replace about 15 lines of naive `memmem` and would need a stream adapter
  for `ByteArray`. Its maps are superseded by `Std.HashMap` and `Std.TreeMap`, which core Lean
  v4.35.0 already ships along with `ByteSlice`, `Array.binSearch` and `Array.qsort`.

**What importing them costs** (import closures computed from the sources)

| Import | Modules pulled in |
|---|---|
| `Mathlib.Computability.RegularExpressions` | 730 (487 Mathlib, 149 `Lean`, 57 Batteries) |
| `Mathlib.Computability.NFA` | 916 |
| `Cslib.Computability.Automata.NA.Basic` | 1,729 (1,461 Mathlib) |
| `Batteries.Data.String.Matcher` | 3 |

A built Mathlib found on this machine occupies 6.9 GB. Mathlib and CsLib each pin an exact Lean
version, so the toolchain could then only move when they do. Build time and binary size with
Mathlib imported were not measured.

**Decision**

- `Leangrep`, `Main` and `Tests` import none of them. For code that executes they would be
  dead imports: nothing in them can be called by a byte-level regex engine, a glob matcher or
  a directory walker.
- They could earn a place in Phase 13 (proofs), on the specification side: stating that the
  HIR denotes a `Language UInt8` and that the engine accepts exactly that language, reusing
  CsLib's closure theorems, and using Mathlib's order and `Finset` lemmas for interval sets.
  If that phase happens, the proofs go in a separate Lake library that imports both `Leangrep`
  and Mathlib, so the executable never depends on them. Nothing in the port has to change now
  to keep that possible.
- Two cautions for that phase. A `partial def` cannot be unfolded in a proof, so functions to
  be verified must first be made total; no import changes that. And ripgrep's semantics
  (leftmost-first, captures, look-around, bytes) are much richer than "is this list in the
  language", so the Mathlib notions cover only part of a specification.
- Batteries: not worth a dependency. Revisit only if Phase 12 wants its KMP.
- **Amended in session 158 (A-24, PR-14).** The proofs go in a separate Lake library in this
  repository, `LeangrepProofs`, which imports `Leangrep` and, until a task needs more, nothing
  else: the candidates planned in Phase 13 need only Lean core (`omega`, `grind`, `simp`; checked
  in session 158). `Leangrep`, `Main` and `Tests` never import it. Adding Mathlib to it (for a
  semantics of the HIR as a `Language UInt8`) is a proposal when a task asks for it.

### D-021 Lean names for a module's main type, and for Rust names that are Lean keywords

Made in session 3 (P1.3), for every later module.

- When a Rust module is named after its main type (`regex_syntax::ast::Ast`,
  `regex_syntax::hir::Hir`), the Lean type takes the module's place and the module's other
  types live in the type's namespace: `Leangrep.RegexSyntax.Ast`, `Ast.Span`, `Ast.Literal`,
  `Hir.Look`, `Hir.HirKind`. This avoids `Ast.Ast`. Rust's constructor functions
  (`Ast::literal(e)`) are the inductive's own constructors (`Ast.literal e`).
- Rust names that are Lean keywords keep their names, declared with guillemets: fields
  `«end»`, constructors `Look.«end»`, `HirKind.«class»`, `LiteralKind.«meta»`, method
  `Repetition.«with»`. Use sites need no guillemets (`span.end`, `.end`, `.class c`,
  `rep.with sub`), measured on v4.35.0.
  Local variables are the exception, since every use would need guillemets: Rust's `at`
  parameter is `pos`. A name that only looks like a keyword keeps its plain form: `type` is
  not reserved in v4.35.0 (`Core.Flags.Defs.type`; session 74).
- Recursive types are one `mutual` block. Inside it, a leaf type written `Ast.Span` is parsed
  as a projection on the type being defined, so the block is preceded by `open Ast in` and
  leaf types are written unqualified. `deriving Inhabited` fails for mutual types; write the
  instance after the block.
- `u32` becomes `UInt32` (so the bound stays visible), `usize` becomes `Nat`. `u64` byte
  offsets, line numbers and counts (searcher, printer) also become `Nat`; nothing relies on
  their wrapping (session 5).
- The same rule applies to a crate named after its main type: grep-searcher's `Searcher` is
  `Leangrep.Searcher`, and its other types are `Searcher.Config`, `Searcher.Sink`, ...
- Rust associated constants keep their upper-case names (`PatternID.MAX`, `LIMIT`, `ZERO`).
  When a method's name is taken by a constructor or a field of the same type, the method
  gets a `?` suffix (`Anchored::pattern()` is `Anchored.pattern?`; `PikeVM::config()` is
  `PikeVM.config?` beside the field `config`; the translator's `Flags::unicode()` is
  `Flags.unicode?` beside the field `unicode`). The suffix marks the clash only: it does not
  say the result is an `Option`. (Fields added in session 74, P10R.9: the practice since
  P3.9, and until then `hir/translate.rs`'s six flag getters had primes instead.)
- Types Rust re-exports at its crate root (`regex_automata::Input`, `PatternID`) live in the
  crate's root namespace (`Leangrep.RegexAutomata.Input`), not the module's.
- An `Api` that mentions types a later task defines takes them as type parameters
  (`RegexAutomata.Api Regex Captures GroupInfo BuildError`); the task that defines `api`
  instantiates them. Nothing is stubbed. Such a parameter hides a namespace of the same name
  inside the structure, so there the namespace is written from one level up
  (`Ignore.Gitignore.Glob` inside `GitignoreApi Gitignore ...`; session 6).
- A module named in the plural of its main type follows the same rule: ignore's `overrides`
  module and its type `Override` give `Ignore.Override.Glob` (session 6).

### D-022 Match bounds are leftmost-first, not those of rg's `ReverseSuffix` strategy

Made in session 72 (P10R.7), from a finding of the review (A-10). It corrects D-006.

- **What rg does.** For a pattern that is not anchored at the start, has no fast prefix
  prefilter, and whose branches share a non-empty suffix literal that gives a fast
  prefilter, `meta` chooses `ReverseSuffix` (`regex-automata-0.4.15/src/meta/strategy.rs:1116-1208`;
  tried at `:170`, before `ReverseInner`). Its search (`:1211-1242` and `:1321-1360`) scans
  for the suffix literal, runs an anchored reverse search from each occurrence, and takes
  the first occurrence from which the reverse search matches; a forward search from that
  start gives the end. It asks the core engines only for an anchored search, when a DFA
  gives up, or when the reverse scan would be quadratic. When a match that starts earlier ends at a later occurrence of
  the literal, the result is not the leftmost-first match: `(?:\w+\.)?\.` on `bar..` gives
  `3..4` and then `4..5`; leftmost-first is `0..5`.
- **Verified** with a Rust program (not kept) linking the reference crate with its default
  features: `meta::Regex::find_iter` gives `[3..4, 4..5]`, and `[0..5]` with
  `hybrid(false)`, which leaves no DFA and so no reverse strategy. For
  `(?:δ(?-u:\w)|(AA)??)_` on `δ__`: `[2..3, 3..4]` and `[0..4]`. Three probes aimed at
  `ReverseInner` (`(?:\w+,)?abcdef\w*` on `1abcdef,abcdef` and two like it) agreed with
  leftmost-first; that strategy was not examined further.
- **What the port does.** Every search runs on the PikeVM (D-006), so every match is the
  leftmost-first one, which is what the regex crate documents.
- **What differs.** The bounds of a match, never whether a line has one: `ReverseSuffix`
  finds a match exactly when one exists, and a match cannot cross a line. So the lines
  printed, `-c`, `-l`, `-v` and the exit code agree, and the review's random runs found no
  difference there. `-o` and `--column` can differ, and so will `-r`, `--json`,
  `--count-matches`, `--vimgrep`, `-b` with `-o` and colour highlighting when they are
  ported. With `-U` (P11.6, P11.7) a match can cross lines, so there the lines printed
  follow the bounds and can differ too. Seen in session 99 (P11.7), on rg 15.2.0:
  `printf 'foo.\nbar\n.\n'` with `-U -n '(?:\w+\.\n\w+\n)?\.'` prints lines 1 and 3 in rg and
  all three in the port (TESTING.md has the four rows: `-n`, `-c`, `-v`, `--vimgrep`). The
  direction is the one the reverse search allows: its match can start later than the
  leftmost-first one, never earlier.
- **Decision.** A known divergence (TESTING.md), not matched now. Matching it means porting
  the strategy, not adjusting the PikeVM: suffix literal extraction
  (`regex-syntax/src/hir/literal.rs`), the prefilter choice and its `is_fast` verdict
  (`util/prefilter/`), a reverse search on P11.16's reverse NFA, and the conditions under
  which Rust falls back to the core engines (`meta/limited.rs`'s quadratic guard, a lazy DFA
  that gives up), since after a fallback rg's result is leftmost-first again. That is Phase
  12 work (PLAN.md lists it there). Phase 11 tasks whose flags print match bounds must keep
  such patterns out of their case files.
- My reading, not checked upstream: this is a bug in regex-automata 0.4.15 rather than
  intended behaviour. Whether a later version changes it is unknown; D-001 pins this one.

### D-023 Rust's `char` predicates use regex-syntax's Unicode 16 tables

Made in session 72 (P10R.7); the practice dates from P2.2 and was recorded only in a module
header.

- regex-syntax's AST parser calls the Rust standard library's `char::is_alphabetic` and
  `is_alphanumeric` (capture names) and `is_whitespace` (the `x` flag). The standard library
  has its own Unicode tables, at the version of the compiler that built the binary. Its
  sources are not in `reference/`.
- The port computes the three predicates from regex-syntax's tables (`ALPHABETIC`, `NUMBER`,
  `WHITE_SPACE`; Unicode 16.0.0), the only Unicode data it has (D-007).
  Amended in session 130 (P12.9): `is_alphabetic` and `is_alphanumeric` answer ASCII
  directly, as the standard library does; same answers (suite `syntax-unicode`).
- The installed rg was built with a newer Unicode: it accepts U+A7CE, unassigned in Unicode
  16, in a capture name. So `(?P<꟎>hello)` compiles in rg and is "invalid capture group
  character" here. Character classes are not affected: both sides take them from
  regex-syntax's tables. `is_whitespace` was not probed.
- Amended in session 141 (P12R.5): the same cause shows in two more places, both probed with
  U+A7CE on the oracle (`ripgrep 15.2.0-1`, rustc 1.97.0): `-S '꟎a'` over `꟎A` (grep-regex
  `ast.rs:136` uses `char::is_uppercase`; rg treats the pattern as mixed-case, exit 1, the port
  does not, exit 0) and `--type-add '꟎:*.x'` (ignore `types.rs:418` uses `is_alphanumeric`; rg
  accepts the name, the port exits 2). Both are rows in TESTING.md's divergence table.
- Decision: accept it as a known divergence (TESTING.md). A second set of tables would
  follow the compiler of one rg build, not the pinned sources (D-001, D-002).

### D-024 DFA engines: what is ported, in what order, and how it is checked

Made in session 80 (planning) from the user's request (A-12). It amends D-006. Every fact
below was read in `reference/` or measured on it with a throwaway Rust program (not kept)
that links the reference crates, as `tools/oracle` does.

- **Ported** (PLAN.md Phases 14 to 16):
  - the reverse path of the Thompson compiler without shrinking, and `meta` building the
    reverse NFA next to the forward one (`meta/strategy.rs:493-520`);
  - byte classes (`util/alphabet.rs`), reading a serialised sparse DFA (`dfa/sparse.rs`,
    `from_bytes`) and searching it (`dfa/automaton.rs`, `dfa/search.rs`);
  - bstr's forward grapheme segmentation on its own precompiled DFA, for
    `--max-columns-preview` (PR-3, option A);
  - the determinizer: its states and transition function (`util/determinize/`), then the
    worklist that fills a dense DFA (`dfa/determinize.rs`);
  - the dense DFA (`dfa/dense.rs`) with acceleration, minimization (`dfa/minimize.rs`),
    serialisation, and the conversion to a sparse DFA.
- **Still skipped:** the lazy DFA (`hybrid/`); the one-pass DFA; `range_trie.rs` and the
  compiler's `shrink` option; prefilters inside the DFA search; overlapping searches; reading
  a dense DFA from bytes; alignment and big-endian data; and any use of a DFA by `meta`
  (PLAN.md Phase 12 lists it as a candidate). So nothing `leangrep` prints changes with these
  phases except through P14.2 (a size-limit error rg also gives) and P11.4b (the new flag).
- **Order.** The user's: reverse NFA; then byte classes, determinization and the sparse DFA
  search; then the dense DFA and minimization. Inside the second phase the reader and the
  search come first, because they are all P11.4b needs. Rust's determinizer is two modules,
  and only `util/determinize/` can be ported before the dense table exists; it is tested by
  walking its states directly, as a lazy DFA would (PLAN.md P15.8). A sparse DFA can only be
  read in Phase 15; building one needs the dense DFA (P16.4).
- **Why bstr's DFA is read and the UAX #29 rules are not written.** The DFA
  (`bstr-1.13.0/src/unicode/fsm/grapheme_break_fwd.littleendian.dfa`, 22,420 bytes, 546
  states, anchored, no accelerated state) is not the current rules: it has no GB9c (the
  reference splits `क्ष`, U+0915 U+094D U+0937, into 0..6 and 6..9, which Unicode 15.1 and
  later keep together), and the Unicode version of its classes is unknown, so rules written
  over the port's Unicode 16 tables (D-023) could differ on any scalar whose class changed.
  Only the DFA gives rg's output by construction.
- **`range_trie.rs` is not needed.** rg never sets `shrink(true)` (`meta/strategy.rs:466`).
  The reference builds byte-identical minimised DFAs with and without it (`\s+` and
  `\p{gcb=Regional_Indicator}` reversed, `\w+` reversed); only unminimised reverse DFAs
  differ (`\w+` reversed: 308,708 and 302,564 bytes). What is lost is Rust's suite test
  `unminimized_nfa_shrink`.
- **Exact targets for the dense builder.** The reference builder, with `minimize`, anchored
  starts and every other option at its default, reproduces byte for byte three files bstr
  ships: `whitespace_anchored_fwd` (`\s+`), `whitespace_anchored_rev` (`\s+`, reversed) and
  `regional_indicator_rev` (`\p{gcb=Regional_Indicator}`, reversed). P16.4 must do the
  same. `simple_word_fwd` (sparse, `\w`) is not reproduced by the reference (its `\w` is
  not the reference's; the cause was not looked into), and bstr's other sparse files come
  from regexes the crate does not hold.
- **Kept exactly as Rust has them,** because bytes and limits are compared: the wire formats;
  dense state IDs premultiplied by the stride; the byte format of a determinizer state (its
  length is the memory the size limits count); the order in which the determinizer finds
  states, `shuffle` moves them and the minimizer numbers them.
- **Little-endian only.** Rust reads and writes native-endian and bstr picks the file by
  `target_endian`; Lean runs on little-endian Linux (D-014). A big-endian file fails the
  endianness check, as it does in Rust on such a machine.
- **Two quirks of the reference, kept:**
  - `ByteSet::from_bytes` (`util/alphabet.rs:808-822`) reads both halves of the set from
    the same offset. A DFA whose quit bytes are `0x80..=0xFF` (the Unicode word boundary
    heuristic) loses them on a round trip through bytes: built, it fails with a quit error
    on `β123` from offset 2; read back, it matches. The quit transitions themselves survive
    (they are in the table); only the look-behind check of `start_state` is affected.
  - The grapheme file's "universal anchored start" field is 9600 while its start table says
    5441. `from_bytes` does not validate the field and a search reads it only with a
    prefilter. The file's header says it was generated by `regex-cli 0.0.1`.
- **One approximation.** `determinize_size_limit` counts the capacity of two Rust `Vec`s
  (`dfa/determinize.rs`, `Runner::memory_usage`); the port counts lengths (P16.1). The limit
  can so trip at a slightly different pattern. `dfa_size_limit` is exact.
- **Task lines changed by this decision.** P11.16 became P14.1, with golden data and two
  more checks in its "done when" line. P11.4b depends on P15.5 instead of Q-12, and its line
  gains `replacement_max_columns_preview1/2` (which P11.3 left for it) and two cases the
  grapheme rule decides.
- **Amended in session 149 (A-21, D-031).** Of "still skipped" above, the lazy DFA is now
  planned (PLAN.md Phase 17), and with it the prefilter branches of its own search
  (`hybrid/search.rs`) and the use of a DFA by `meta`. The dense search's prefilter branches,
  overlapping searches, the dense reader and the dense DFA inside `meta` stay skipped.
- **Added by session 80 beyond the user's three items,** each for a stated reason, and
  kept by the user (A-13): P14.2 (it ends a recorded divergence, and PLAN.md's Phase 12 already
  asked for it); P15.5 as a task of its own before P11.4b (bstr's segmentation with its own
  golden data); P16.4 (serialisation and `to_sparse`: without it there is no byte-exact
  check of the builder and no sparse DFA other than bstr's files).

### D-025 Search options, multi-line, JSON and stats: the reference's behaviour to keep

Made in session 96 (planning) from the user's request (A-14), for PLAN.md P11.5 to P11.8b.
Every fact below was read in `reference/` or seen on rg 15.2.0; serde_json is not in
`reference/`, and its escape table was read in the Cargo registry's 1.0.142 and 1.0.154
(identical; ripgrep's `Cargo.lock` pins 1.0.150, between them).

- **Most of the plumbing exists.** `HiArgs`, grep-regex, the searcher and the summary
  printer already carry every P11.5 option (PLAN.md lists where). P11.5 is the flags,
  `human.rs` and tests; P11.5 also ports the `update`s of `-U` and `--no-pcre2-unicode`
  (the flags stay rejected) so that `test_stop_on_nonmatch` and `test_no_unicode` are
  ported whole.
- **`--dfa-size-limit` changes no output.** rg passes it to `hybrid_cache_capacity`
  (`regex/src/config.rs:255`). When the lazy DFA cannot be built with that capacity,
  `meta` logs and goes on without it (`regex-automata-0.4.15/src/meta/wrappers.rs`,
  `Hybrid::new`: `debug!`, then `None`). The port has no lazy DFA, so accepting and
  ignoring the value is exact.
- **`human.rs` moves from P11.9 to P11.5:** both size-limit flags parse their value with it.
- **`--count-matches` meets D-022.** It counts what `-o` prints: rg prints `2` for
  `--count-matches -e '(?:\w+\.)?\.' f` on `bar..`; the port's `-o` finds one match. P11.5
  records the row under TESTING.md "Known divergences".
- **Multi-line search searches the rest of the buffer as a new haystack.**
  `MultiLine::find` calls the matcher on `&slice[pos..]` (`searcher/src/searcher/glue.rs`),
  so look-around at `pos` sees the start of a haystack: `^`, `\A` and `\b` can match right
  after the previous match. The port keeps this by searching a copy of the rest of the
  slice (quadratic in matches per file, a performance note), not with `findAt`, which would
  see the bytes before `pos`. Amended in P12.8b (session 129, PR-8): it searches the window
  `slice[pos..]` (`Matcher.findWindow`, `Input.haystackStart`) with the same answers, and no
  copy.
- **Multi-line binary detection reads 64 KiB.** `MultiLine::run` looks for the binary byte
  in the first `DEFAULT_BUFFER_CAPACITY` bytes only; a NUL byte after them is never seen,
  and rg prints matches after it (`sherlock-nul.txt` has such a byte).
  Added in session 98 (P11.6), seen on rg 15.2.0: the range of each match is looked at too,
  as in every strategy (`Core::sink_matched` calls `detect_binary` on it), so a NUL inside a
  matched range past those 64 KiB is found when that match is reported (`rg -U 'a.a\n'`
  prints `binary file matches (found "\0" byte around offset N)`), while one in a line no
  match covers is never seen (`rg -U 'a\n'` prints both matches). The port does the same.
  Also: a pattern that cannot match `\n` makes rg search line by line even with `-U`
  (`multi_line_with_matcher`, through the matcher's non-matching bytes), so a P11.7 case
  that is to exercise `MultiLine` needs a pattern that can match `\n`.
- **A heap limit fails at exactly its size.** `fill_multi_line_buffer_from_reader` fails
  when its buffer is full and cannot grow, before it reads the end of the input; so an input
  of exactly `heap_limit` bytes fails (`big_error_multi_line` depends on it).
- **Elapsed times.** All three sinks set `start_time = Instant::now()` in `begin`
  (`standard.rs:843`, `summary.rs:704`, `json.rs:804`), overwriting the value set when the
  sink is made, and add the elapsed time in `finish`. The JSON printer writes it into every
  `end` message, so a clock must be read inside the pure printer: PR-4.
- **Times are compared after normalisation, nothing else is.** A new harness mode
  (`t_timed`, P11.8a) replaces only the numbers of the two time lines of `--stats` and of
  JSON duration objects. Everything that does not depend on the clock stays exact: the
  `bytes_printed` of an `end` message counts the output before that message, so the varying
  width of a time never reaches another number.
- **`NiceDuration` rounds to the microsecond from integers.** Rust formats the `f64`
  `secs + nanos / 1e9` with `{:0.6}`, which can round the other way when the seventh decimal
  is a 5. Normalisation hides it; the code carries a `ponytail:` marker.
- **JSON text is serde_json's.** Printer messages keep the order of the `serialize_field`
  calls (`jsont.rs`), but `print_stats` builds its summary with `serde_json::json!`, a map
  with sorted keys, so the summary line's keys are sorted at every level (seen on rg).
  Strings escape `"`, `\`, `\b`, `\t`, `\n`, `\f`, `\r` by name and every other byte below
  0x20 as `\u00xx` in lower-case hex (`\u001f`, `\u000b`, seen on rg); DEL, `/` and
  non-ASCII text are written as they are. Bytes that are not UTF-8 are `{"bytes":…}` in
  standard base64 with padding (`jsont.rs`). A path is `{"text":…}` when its bytes are UTF-8 and
  `{"bytes":…}` when they are not (`Data::from_path`; the port's paths are OS strings, D-008, and
  P11.15c made `Data.ofPath` follow Rust: it was always `text` before, A-18).
- **No pretty JSON.** rg always builds the printer with `pretty(false)` (`hiargs.rs:600`), so
  neither `JSONBuilder::pretty` nor serde_json's pretty formatter is ported.
- **`-j2` in two rgtests.** `f411_parallel_search_stats` prints the matches of two files,
  whose order changes between runs of rg with two threads, so it is ported without `-j2`
  (the harness's `-j1` applies; the statistics it checks are sums). The quiet variant prints
  only statistics and keeps `-j2`.
- **Task lines changed by this decision** (CLAUDE.md rule 4; A-14 asked for them): P11.5's
  case floor rose from 35 to 45 and its line names its rgtests and unit tests; P11.6 gained
  its Rust and Lean lists and a run-time record; P11.7 gained a case floor (45), the 28
  `standard.rs` tests and 20 rgtests by name, and a dependency on P11.5 and P11.4b; P11.8
  became P11.8a (stats) and P11.8b (JSON), each with its own line and a dependency on P11.7
  (cases with `-U`).
  P11.9 no longer ports `human.rs`; P11.11 also ports the `-f` command of `f740_passthru`.

### D-026 `--regex-size-limit` applies to every pattern, not only those rg builds an NFA for

Made in session 97 (P11.5), from a difference the case file's probes found; like D-022, a
strategy of `meta` that the port does not have.

- **What rg does.** `meta`'s `strategy::new` (`regex-automata-0.4.15/src/meta/strategy.rs:77-135`)
  tries two strategies before it builds any NFA: `Pre::from_prefixes` (`:224-304`), when the
  prefix literals that `util/prefilter::prefixes` extracts are exact, the regex has one
  pattern (grep-regex joins all of rg's patterns into one), no explicit capture group, no
  look-around, leftmost-first semantics, and a prefilter can be built from the literals; and
  `Pre::from_alternation_literals` (`:314-323`, `meta/literal.rs`), for an alternation of at
  least 3,000 plain literals. Neither runs when the regex is anchored at the start. When one
  applies, no NFA is compiled, so `nfa_size_limit`, which is where `--regex-size-limit` goes
  (`regex/src/config.rs:245`), is never checked.
- **Seen on rg 15.2.0** (session 97), with `--regex-size-limit 0` on a file holding the lines
  `foo bar` and `123abc`: `foo`, `-e foo -e bar`, `-i foo`, `-F 'f.o'`, `a|b|c`, `[abc][123]`
  and `foo(?:bar)` build and search (exit 0 or 1); `^foo`, `foo(bar)`, `foo\b`, `-w foo`,
  `-x foo`, `fo+` and `\d` fail with exit 2, as in the port.
- **What the port does.** Every pattern compiles to a forward NFA, and to the reverse NFA when
  Rust would (P14.2), each under the limit: the boundaries found by bisection agree with rg
  to the byte (`later-search.sh`).
- **What differs.** Only whether a pattern of the first kind builds under a limit smaller than
  its NFA. With the default 100 MiB that needs literal patterns of megabytes, from many `-e`
  or from `-f` (P11.11a, which measures it) with a long word list.
- **Decision.** A known divergence (TESTING.md), not matched now: matching it needs the
  prefix literal extraction of `regex-syntax/src/hir/literal.rs`, `util/prefilter/`'s
  `prefixes` and `Choice::new`, which are Phase 12 work, as for D-022. No case file uses a
  pattern of the first kind with `--regex-size-limit`.
- **Narrowed in session 125 (P12.5).** `Pre::from_prefixes` is ported, so the port builds no
  NFA for a pattern of the first kind whose literals are one needle or single bytes (`foo`,
  `-F 'f.o'`, `a|b|c`, `[abcd]`, `foo(?:bar)`; checked on rg again and now in
  `later-search.sh`). The divergence is left for several needles longer than a byte, which
  rg answers with Teddy or Aho-Corasick (`-e foo -e bar`, `-i foo`, `[abc][123]`), and for
  `Pre::from_alternation_literals`.
- **Closed in session 145 (P12.11).** The several-needle shapes are `Pre` too (Rabin-Karp), so
  `-e foo -e bar`, `-i foo` and `[abc][123]` build under `--regex-size-limit 0` as on rg; their
  rows are out of TESTING.md's known divergences and the cases are in `later-search.sh`. Only
  `Pre::from_alternation_literals` (at least 3,000 plain literals) is left.
- **Closed in session 253 (P18.6i).** `Pre::from_alternation_literals` is ported: a plain alternation of 3,000
  literals or more builds no NFA, so it searches under any `--regex-size-limit`, as on rg (`needles.sh`:
  `--regex-size-limit 0` with 3,000 literals, with 2,999, and with `-w`). No case of this decision is left open.
  **Amended in session 254 (P18.6i2, A-39).** This holds up to the byte budget of the Aho-Corasick builder (1,048,576 needle bytes): above it the pattern is `Core`
  again, an NFA is built, and `--regex-size-limit` applies as it did before P18.6i, where rg searches.

### D-027 Walker, filter, input, configuration and diagnostic flags: what to keep, what differs

Made in session 102 (planning) from the user's request (A-16), for PLAN.md P11.9a to P11.13.
Every fact below was read in `reference/` or seen on rg 15.2.0, run as `scripts/difftest.sh`
runs a case. Read: `core/flags/defs.rs` (the 24 flags' updates and tests), `lowargs.rs`
(`SortMode`, `supported`), `hiargs.rs` (`from_low_args`, `sort`, `walk_builder`, `State`,
`Patterns`, `Paths`, `types`, `globs`, the log lines), `parse.rs` (all), `config.rs`,
`logger.rs`, `messages.rs`, `main.rs` (`search`, `files`, `types`), `haystack.rs`,
`search.rs`; `cli/src/pattern.rs`; `ignore/src/walk.rs` (`add_ignore`, `skip_entry`,
`skip_filesize`), `types.rs` (`definitions`, `clear`, `add_def`); `walkdir-2.5.0/src/tests/`;
bstr's `io.rs` (`for_byte_line`); the rgtests TESTING.md lists for these tasks; every
`log::` call in the ripgrep crates. Compared with the Lean tree: what `HiArgs`, the walker,
`Messages` and `Types` already carry (PLAN.md lists it).

- **Most of the plumbing exists.** P8.5 ported the walker options and P9.4 the `HiArgs`
  fields, so P11.10 is the eleven `update`s and tests, and P11.9a adds only `sort`,
  `SortMode::supported` and the five `update`s.
- **`--sort created` is "not supported" in the port.** Lean's `IO.FS.Metadata` has no creation
  time (SCOPE.md already says so). Rust's `SortMode::supported` returns "sorting by creation
  time isn't supported" when `created()` fails; the port always takes that branch, so
  `--sort created` exits 2. rg on Linux reads a birth time through `statx` and sorts (seen on
  tmpfs). A known divergence (a TESTING.md row in P11.9a), not matched: it needs `statx`
  through FFI (D-014's kind of gap).
- **`--sortr path` compares components.** `HiArgs::sort` reverses `Path::cmp`, which compares
  component sequences, not bytes: rg lists `a+` before `a/b` with `--sortr path`. Ascending
  `path` is the walker's per-directory name sort, which is bytewise. Both sorts are stable;
  a haystack without metadata (stdin) sorts last ascending and first descending.
- **Access times in the harness.** Both binaries run in the same directory one after the
  other. On a `relatime` mount the first one's reads can move atimes the second sorts by, so
  the case files set each atime to a future date, which `relatime` never moves. The two
  rgtests that search files sorted by access time (`sort_accessed`, `sortr_accessed`) get the
  same lines added to their setup (a deviation from Rust's setup, for the harness only).
- **walkdir's own tests get a task (P11.9b).** PORT_MAP.md listed them for P11.9 without a
  "done when". 37 of the 48 test what the port has; 11 test options not ported (`max_open`,
  `contents_first`, `same_file_system`, `filter_entry`, `sort_by`, `follow_root_links(false)`)
  or Rust traits. They are the direct check of `-L`'s loop detection by `realPath` (D-014).
- **`--ignore-file` is never case-insensitive.** `add_ignore` builds its matcher without the
  builder's `ignore_case_insensitive` (`walk.rs:754`), and the port's `addIgnore` does the
  same. `--no-ignore` leaves `--ignore-file` on; `--no-ignore-files` turns it off.
- **`-f`.** Lines as bstr's `for_byte_line` gives them (`\n` and `\r\n` stripped, a last line
  without a newline counts); the empty file means no pattern (exit 1), an empty line the
  empty pattern (every line matches). `pattern_from_os` is not ported (D-008).
- **A configuration line that is not UTF-8 is kept as an argument (P11.15a, A-18).** On Unix
  rg keeps it as an `OsString`. P11.11b, whose arguments were `String`s (D-008, A-8), took
  Rust's other behaviour, for systems whose arguments must be Unicode (`config.rs:164`, the
  non-Unix `error` test): the line was reported and left out, a known divergence. P11.15a
  `decode`s every line (D-008 as amended), so `parseReader` reports nothing, as Rust's Unix
  branch does, and its test is Rust's Unix `error`.
- **`--help` in the configuration file.** rg's second parse sets the special mode, and
  `HiArgs::from_low_args` then panics on its `assert_eq!` (exit 101). The port's
  `fromLowArgs` already returns that as an error (exit 2). A known divergence (a TESTING.md
  row in P11.11b), not matched: a panic is not a placeholder for behaviour to copy.
- **Logging: the `core` crate's lines only.** rg's `--debug` and `--trace` go through the
  `log` crate, a global facade every crate calls. The port logs the lines of `core`
  (`config.rs`, `parse.rs`, `hiargs.rs` but its PCRE2 and hyperlink lines, `haystack.rs`,
  `search.rs`) through a new `Core/Logger.lean`. The other crates' lines are not ported: in
  the pure core they cannot be (D-005), and the IO modules of other crates would need a
  facade below `core`. This is enough for D-015, which compares only whether stderr is
  empty: every run that gets past the special modes logs from `config.rs` or `parse.rs`
  first, and `--debug --version` logs nothing in both. Extending it is PR-5, asked as Q-15.
  Amended by P11.18 (session 132; PR-5 option A, A-20): the facade is `Leangrep/Log/IO.lean`
  (level and installed logger; `Core/Logger.lean`'s `init` installs rg's format). The IO
  modules of other crates log through it: `walk.rs:1998`, `:2011`, `:2014`,
  `gitignore.rs:409` (also for the ignore files `Dir.lean` reads: its `FileSystem IO` instance
  logs, telling the `.git` and `commondir` reads apart by name), `cli/src/lib.rs:209` (with
  `is_file`, `is_fifo` and `is_socket` from `fstat` since P12R.2b), `searcher/mod.rs:697`, `:702`,
  `:711`. Lines Rust logs from code the port keeps pure (globset, grep-regex, regex-automata,
  the searcher's strategy lines, `dir.rs`) stay unported, as do `hiargs.rs:1278`/`:1288`.
- **Suggestions.** `find_similar_names` compares a Jaccard index with `0.4` in `f64`; the port
  compares `5 * intersection ≥ 2 * union` in `Nat`, which decides the same for every pair of
  counts (only 2/5 is that close to 0.4). The expected lists in P11.12 were printed by rg.
- **Splits (rule 7).** P11.9 became P11.9a (flags, sorting) and P11.9b (walkdir's tests);
  P11.11 became P11.11a (`-f`, `pattern.rs`) and P11.11b (`config.rs`, messages, buffering).
  Each half is one Rust area with its own suite and case file, and the halves can run in
  parallel. P11.12 depends on P11.11b, whose `parseLow` and `Config.lean` it logs from.
- **The four rgtests that need two tasks** (`f1138_no_ignore_dot`, `f1414_no_require_git`,
  `f1420_no_ignore_exclude`, `f1466_no_ignore_files`: `--sort path` with a P11.10 flag) move
  to P11.13, so P11.9a and P11.10 do not depend on each other.
- **Parallel runs.** The coordinator may run P11.9a, P11.9b, P11.10, P11.11a and P11.11b in
  separate worktrees. To keep merges mechanical, rows several tasks would share (PORT_MAP.md
  `flags/defs.rs`, `flags/hiargs.rs`, the `misc.rs`, `feature.rs`, `regression.rs` rows,
  and `Defs.lean`'s header counts) are left as they are by those tasks and rewritten by
  P11.13 from their PROGRESS.md entries. Rule 9 still holds: their status does not change
  until P11.13 (the two flag rows stay `in progress`, the test-file rows `done`).
- **Task lines changed by this decision** (CLAUDE.md rule 4; A-16 asked for them): the
  one-line P11.9 to P11.13 of session 0 became PLAN.md's P11.9a, P11.9b, P11.10, P11.11a,
  P11.11b, P11.12 and P11.13, each with its own "done when". P11.9 no longer names the four
  `walk.rs` tests (P8.5 ported them). P11.13's line now names the four rgtests above and the
  four that stay waiting for P11.14 and P11.15.

### D-028 UTF-16 transcoding and names that are not UTF-8: where the behaviour comes from

Made in session 110 (planning) from the user's request (A-17), for PLAN.md P11.14a, P11.14b and
P11.15a to P11.15d. Every fact below was read in a source or seen on a binary in that session.

**P11.14: the decoder is in two crates that were not in `reference/`.** grep-searcher wraps
every input in `encoding_rs_io::DecodeReaderBytes` (`searcher/mod.rs:322-328`, `:740-743`,
`:946-949`), which runs `encoding_rs`'s UTF-16 decoder. Neither crate was fetched (D-002), and
the PLAN line of session 0 named only `searcher/mod.rs`. Both are in ripgrep's lockfile:
encoding_rs 0.8.35 (sha256 `75030f3c…`, found in the local cargo cache), encoding_rs_io 0.1.7
(`1cc3c565…`, downloaded from crates.io), each checked against `Cargo.lock`; session 110 read
them from those copies. D-002 is amended so that P11.14a fetches them, with cfg-if 1.0.4
(encoding_rs's one dependency) so that `tools/oracle` can build them offline.

- **What decides the bytes.** encoding_rs's UTF-16 decoder is the WHATWG one: an unpaired high
  surrogate followed by a non-surrogate unit gives U+FFFD and the unit is decoded; a lone low
  surrogate gives U+FFFD; at the end of input a pending high surrogate, a pending odd byte, or
  both together give one U+FFFD (`utf_16.rs`, `Malformed(3, 0)` for the pair).
  `new_decoder_with_bom_removal` removes a BOM of its own byte order at the start of what it is
  given, so after `BomPeeker` has stripped the first BOM, a second one of the same order goes
  too (`FF FE FF FE` gives nothing), and one of the other order stays as U+FFFE.
- **What decides the read sizes.** `DecodeReaderBytes::read` (`transcode`) decodes from an
  internal buffer of 8 KiB (`SearcherBuilder::build` passes `vec![0; 8 * (1 << 10)]`) and
  returns as soon as one `decode_to_utf8` call has written something: when a call writes
  nothing it refills the buffer with one underlying read and tries again, and at the end of
  the input it flushes. `BomPeeker` reads 3 bytes first and, with a UTF-16 BOM, hands the
  third byte out alone, so the first fill holds one byte, which decodes to nothing; the same
  `read` then refills with 8 KiB and returns about 4 KiB of ASCII output, and so does each
  later read. A caller buffer under 4 bytes goes through `TinyTranscoder` (7 bytes).
  encoding_rs needs 3 free bytes for a BMP unit and 4 for an astral one, and its fast path
  needs 4 bytes of room before it writes anything (`handles.rs:285`, `:946`, `:954`).
- **The read sizes are visible.** Seen on rg 15.2.0: a UTF-16LE file of 17,896 bytes with
  `foo first` on line 1 and a U+0000 at offset 8,303 of the transcoded text prints `1:foo
  first`, then `binary file matches (found "\0" byte around offset 8303)`; the UTF-8 file with
  the same text prints only the message (its first 64 KiB read holds the NUL). Walked rather
  than named, the UTF-16 file prints its match and `WARNING: stopped searching binary file
  after match`, the UTF-8 one nothing. On stdin the two agree (stdin is already read in pieces
  of 8 KiB, P10R.3). A port that decodes the whole file, or 64 KiB at a time, passes every
  small case and fails these. So P11.14 ports `read`, `transcode`, `tiny_transcode`, `fill`,
  `BomPeeker` and the decoder's space checks literally, and checks them against golden data
  from the two crates (TESTING.md section 3).
- **Offsets and counts are of the transcoded bytes.** Line numbers, `-b`, `--column`, JSON
  `absolute_offset`, `bytes_searched` and the binary offset all count UTF-8 output: on
  `foo bar\nbaz\nquux foo\n` in UTF-16LE (44 bytes with the BOM) rg prints `-b -o foo` as `0:foo`,
  `17:foo` and reports `"bytes_searched":21`. A U+0000 code unit becomes a NUL byte, so binary
  detection sees it (`offset 1` for `a`, U+0000). A UTF-16 file without a BOM is not
  transcoded and stays binary.
- **What is not ported.** The encoder, every other encoding, encoding_rs's UTF-8 decoder (rg sets
  `utf8_passthru(true)`, so a UTF-8 BOM never builds one), the lifecycle states only a sniffing
  or UTF-8 decoder reaches, and the builder's `encoding` and `bom_override` (they matter only
  with `--encoding`, which stays out of scope). The tests that need them are listed, not
  ported (PLAN.md P11.14a, P11.14b).
- **No `--encoding`.** `f1_utf16_auto` passes only a pattern; `f1207_auto_encoding` passes `-a`
  and asserts exit 1. `f1_utf16_explicit` and `f1207_ignore_encoding` use `-E` and stay not
  applicable. SCOPE.md does not change.
- **Split (rule 7).** P11.14a is encoding_rs's decoder with its tests and golden data; P11.14b is
  encoding_rs_io's reader, the searcher's use of it, the case file and the two rgtests. Each
  half is one crate.

**P11.15: what Lean v4.35.0 can and cannot do with bytes that are not UTF-8.** Measured with
compiled probes (not committed) on a directory holding `foo\xffbar`:

- `main`'s arguments: a byte that is not UTF-8 arrives as U+FFFD (`a\xffb` is `61 EF BF BD
  62`). `/proc/self/cmdline` holds the raw bytes (`61 FF 62`), readable with
  `IO.FS.readBinFile`: no FFI needed for arguments (Linux only, as D-014 already is).
- `System.FilePath.readDir`: `foo\xffbar` arrives as `foo�bar` (D-008), and opening or
  `lstat`-ing that name fails (`no such file or directory`). `IO.FS.DirEntry.fileName` is a
  `String`, and nothing in `Init/System/IO.lean` or `Std/Internal/UV/` takes or returns a path
  as bytes.
- Lean opens and stats `/proc/self/fd/N` for a descriptor N that refers to such a file; its
  `realPath` comes back with U+FFFD again.
- A subprocess works without FFI: `find DIR -mindepth 1 -maxdepth 1 -printf '%y %f\0'` read
  through a piped `IO.Process.spawn` gives the raw names, and
  `sh -c "v=\$(printf '…\\377…X'); exec cat -- \"\${v%X}\""` (every byte octal-escaped, `X`
  against command substitution's newline stripping) streams the file's bytes.
- A C shim builds, but not from `lakefile.toml`: Lake's TOML loader knows only `lean_lib`,
  `lean_exe`, `input_file` and `input_dir`. In a scratch project with a `lakefile.lean`, a
  `target` built by `buildO … "cc"` and an `extern_lib`, a ten-line `readdir` wrapper returned
  `66 6F 6F FF 62 61 72`. The toolchain's own clang cannot compile it (`dirent.h` not found: it
  runs with `-nostdinc` and the toolchain as sysroot), so the system C compiler and libc
  headers become a build dependency (here GCC 16.2.1).
- rg's behaviour (seen): it prints such names as raw bytes (walked, `--files`, and given as an
  argument, `r210`); its JSON gives `{"bytes":"Zm9v/2Jhcg=="}` for the path (`notutf8`);
  `--sort path` orders bytes (`foo\xffbar` before `ok`). A pattern argument that is not UTF-8
  exits 2 (`pattern given is not valid UTF-8`, `hiargs.rs:1002`), as do `-e` and `-g` values
  (`value is not valid UTF-8`, `defs.rs:7580-7592`, `convert::str` and `convert::string`);
  leangrep searches for U+FFFD instead (exit 1) or takes the glob (exit 0). TESTING.md "Known
  divergences" has these rows now.
- So P11.15 is three pieces. Arguments (`r210`'s name, the pattern and `-g` cases, the
  configuration line of TESTING.md) need only `/proc/self/cmdline` and a way to carry the
  bytes. Listing and opening need FFI, which part 1's policy rules out for file IO, or
  subprocesses, which keep to its letter (`IO.Process` is standard library) but run other
  programs to read files; so only the user can choose (PR-6, Q-16). Carrying the bytes inside the port
  touches the signatures of `Ignore/Api.lean`, `Printer/Api.lean` and the walker if paths
  become `ByteArray`, and none if they stay `String` with an escape (PR-6 part 2). PLAN.md
  specifies the tasks for every option; none starts before Q-16 is answered. (It was, as A-18:
  option A and part 2a, so P11.15a to P11.15d are the tasks.)

**Parallel runs.** P11.14 and P11.15 share no Lean module (PLAN.md "Parallelism (P11.14 and
P11.15)"). New decisions get numbers reserved per track, so a merge never renumbers a decision
cited in a module header: D-029 for P11.14's track, D-030 for P11.15's.

### D-029 The encoding_rs port: the shape of a call, the two panics, and the reader

Made in session 111 (P11.14a). The number is the P11.14 track's (PLAN.md "Parallelism (P11.14
and P11.15)"); P11.14b added its bullet (the reader, below). Binds `Leangrep/EncodingRs.lean`, `Leangrep/EncodingRsIo.lean` and what calls them.

- **A call.** `Decoder.decodeToUtf8 dec src room last (start := 0) (stop := src.size)` and
  `decodeToUtf8WithoutReplacement` (same arguments) return `Decoded`: the result, `read` (counted
  from `start`), the written bytes (`written` is their count), `hadErrors` (only `decodeToUtf8`)
  and the decoder's new state. Rust writes into the caller's `dst` and mutates `self`; a Lean
  call cannot, so the caller copies `bytes` where it wants them. `stop` goes beyond the PLAN
  line (a start offset): encoding_rs_io decodes `buf[pos..buflen]` of its fixed 8 KiB buffer,
  and a stop offset spares P11.14b a copy of that slice on every `read`.
- **Encodings.** `Encoding` has `UTF_8`, `UTF_16LE`, `UTF_16BE`, because `for_bom` returns the
  UTF-8 BOM too. `Encoding.newDecoderWithBomRemoval .UTF_8` is `none`: rg never builds a UTF-8
  decoder (`utf8_passthru`, D-028), so `VariantDecoder` has only its `Utf16` arm and
  `DecoderLifeCycle` the six states a UTF-16 removing decoder reaches.
- **Two panics stay panics.** encoding_rs panics on a decoder that has finished (a call after
  `last` returned `InputEmpty`), and when a call that starts after a lone first BOM byte
  (`FF` for UTF-16LE, `FE` for UTF-16BE) has less than 4 bytes of room, with input or `last`
  (`decode_to_utf8_after_one_potential_bom_byte` decodes that byte alone and its `OutputFull`
  arm is a `panic!`). Both are caller errors in Rust, and the port keeps them as `panic!` with
  `-- unreachable:`; the reader does not reach them (its decode room is always at least 4
  bytes, below). The golden corpus reaches neither: the oracle ends a record after the call that
  finishes the decoder, and `scripts/utf16-corpus.py` raises the room of the call after a lone
  first byte to 4 (the oracle stops with a message if it did not).
- **Golden data.** `utf16.jsonl` records are one decoder driven through steps `feed:room:last`;
  the oracle keeps a cursor, feeds `input[pos..pos+feed]`, and moves it by each call's `read`
  (TESTING.md section 3). The records pin `read`, `written` and the bytes of every call,
  including `OutputFull` rooms from 0, which a caller must not loop on.
- **Not an `Option`.** `max_utf8_buffer_length` returns a `Nat`: Rust's `None` is `usize`
  overflow.
- **The reader (P11.14b, session 112).** `Leangrep/EncodingRsIo.lean` ports encoding_rs_io's
  `util.rs` and `lib.rs` as one module, on top of the decoder above.
  - *Shape.* A reader is a value (`Searcher.Reader`): `read r n` returns the bytes and the new
    reader, in `ExceptT String m`; an error loses the reader, so Rust's empty-BOM care after a
    failed peek is not ported. A read of `n = 0` returns nothing without asking the underlying
    reader (the class says `n > 0`; Rust's `&[u8]` and `File` return 0 for an empty buffer).
    The internal buffer is `buf` (Rust's `buf[..buflen]`, so `buflen` is `buf.size`) with a fixed
    `bufCapacity`; a decode call reads `buf[pos..buflen]` through the start and stop offsets
    above.
  - *Builder.* `stripBom` and `bomSniffing` only; `utf8_passthru` is always on, `encoding` and
    `bom_override` are left out (D-028). `searchReaderWith` builds it as `SearcherBuilder::build`
    does: `stripBom` and `bomSniffing` both `Config.bomSniffing`, an 8 KiB buffer.
    `DecodeReaderBytes.new` is the default builder (`stripBom` false), with pass-through on.
  - *The read sizes are Rust's.* `BomPeeker` peeks 3 bytes and hands them out as a read of
    their own even with `strip` off, so `bomSniffing := false` still cuts the first read at 3
    bytes (the old `BomReader` did not). `transcode` returns as soon as one decode call wrote
    bytes and flushes with `last` only after a refill returned nothing. The golden `reader`
    records and the `late` and `vlate` cases of `later-utf16.sh` check it.
  - *A quirk kept.* `transcode` checks `exhausted` before it reads the tiny transcoder: a caller
    that asks for fewer than 3 bytes at a time gets only that many bytes of a U+FFFD that ends
    the input, and the rest is dropped (a call of 3 or more gets all 3 bytes). The golden
    records with caller sizes 1 and 2 pin it, and `Tests/EncodingRsIo.lean`'s `D-029
    preconditions` check states it. No case against rg shows it (rg's line buffer asks for its
    free space, 64 KiB at first); a literal port matches rg whatever the sizes.
  - *The two panics above are not reached.* A decoder is called again only while the reader is
    not `exhausted`: `fill` sets it when the underlying reader returns nothing, `transcode`
    checks it first, and the flush with `last`, the call that finishes the decoder, is the last
    one. Every decode call has room for at least 4 bytes: the caller's buffer when it has 4 or
    more, `TinyTranscoder`'s 7 otherwise. The reader corpus puts every input of the `decode`
    corpus (so also the lone first BOM byte and the doubled BOM) behind each BOM, the UTF-8 BOM
    and nothing, and reads it at 1, 2, 3, 4 and 65,536 bytes and in a cycle, with an internal
    buffer of 8 KiB and, for the short ones, of 4, 5 and 7 bytes; `Tests/EncodingRsIo.lean`
    also reads with one byte per underlying read (`D-029 preconditions`). The driver runs with
    `LEAN_ABORT_ON_PANIC`, so a panic would abort it. Two mutants of the port survive, and both
    are equivalent: `fill` keeping no unread tail (`pos < buflen`), which Rust says no test
    reaches either, because a decode with room for 4 bytes either consumes its input or writes
    bytes; and `detect` with the pass-through test negated, because a UTF-8 BOM has no decoder
    to build (`newDecoderWithBomRemoval` is `none` for `UTF_8`).
  - *Golden `reader` records.* `scripts/utf16-corpus.py` and `tools/oracle utf16` (TESTING.md
    section 3). The corpus reads the `late` file at the sizes `LineBuffer` asks for (`[65536,
    65521, 65520]`, measured by the suite with a logging reader).

### D-030 The OS layer: how the C shim is built and used

Made in session 114 (P11.15b), under A-18 (option A). This is what the shim is, so that
P11.15c and P11.15d (and a later merge) use it as built.

- **A second C file (P13.12, session 196, A-26).** `c/leangrep_memchr.c` (`memchr` and
  `memrchr` over libc, for `Memchr.memchr` and `Memchr.memrchr`) is built the same way: a
  `target leangrep_memchr.o` and an `extern_lib leangrep_memchr` in `lakefile.lean`. Its
  functions take the array and both `Nat`s borrowed and return an `Option Nat`.
- **One C file, flat bytes.** `c/leangrep_os.c` has five functions (`open`, `close`, `stat`
  and `lstat` as one with a flag, `realpath`, `read_dir`), each one libc call plus its error
  handling. P12R.2a (session 135) added a sixth, `read` (one `read(2)` of a descriptor,
  retried on `EINTR`, the bytes it got; `Os.IO.readStdin`, see the last bullet). P12R.2b (session 136) added a seventh, `fd_kind` (`fstat` of a descriptor: file, FIFO, socket or other; `Os.IO.stdinKind`), which replaces the D-014 stdin heuristic in `Cli.isReadableStdin`. P12R.4 (session 140) added an eighth, `fd_stat` (`fstat` of descriptor 1, for `stdout_handle`), and made `stat`'s result nine words, the last two the device and inode (`Os.IO.fileId`, `stdoutStat`); the D-014 stdout heuristic is replaced. Paths come in as `ByteArray`s (`Os.encode`). Results that hold several values are
  one `ByteArray` of fixed layout (stat: seven 8-byte little-endian words; read_dir: kind byte
  (0 to 3, or 4 for `d_type` unknown: P11.15d), name, NUL, per entry), and `Leangrep/Os/IO.lean` builds `IO.FS.Metadata`, `SystemTime` and
  the entry array from them, so no Lean object layout is written in C (a layout change in a
  toolchain would otherwise break it silently).
- **The ABI of Lean v4.35.0** (read from the C that Lean emits, and proved by a probe that
  linked and ran before the shim was written): an `IO` extern takes no world argument
  (`lean_io_metadata(lean_object*)`); `@&` arguments are borrowed; `Bool` is `uint8_t`,
  `UInt32` `uint32_t`; an `IO UInt32` is `lean_io_result_mk_ok(lean_box_uint32(n))`; a failure
  is `lean_io_result_mk_error(lean_decode_io_error(errno, file name))`, with the file name a
  `String` made by `lean_mk_string_from_bytes` (U+FFFD for bytes that are not UTF-8). Lake
  v5.0.0 still takes `extern_lib` (its README calls it deprecated for `moreLinkObjs`; it builds
  without a warning, so the plan's form stays). Its `lean_lib`s need nothing: the static
  library is linked into an executable only when its code calls a shim function, so `leangrep`
  has the symbols from P11.15c on and the test driver has them now.
- **Which calls go through the shim.** `readDir`, `metadata`, `symlinkMetadata` and `realPath`
  always do (one code path, which `Tests/Os.lean` compares with the standard library field by
  field; `d_type` gives `readDir` its file types with no `lstat` per entry, and for `DT_UNKNOWN`
  the shim reports kind 4 and Lean `lstat`s the entry, as walkdir's `file_type` does: P11.15d).
  `openRead` uses
  `IO.FS.Handle.mk` for a path with no escape character and no NUL, so an ordinary file costs
  no extra `open`/`close` and needs no `/proc`; a path with an escape goes to the shim, whose
  descriptor `openRead` opens as `/proc/self/fd/<n>` and closes (Linux only, D-014). A NUL in a
  path is `invalid argument` from every function, never a truncated path (Rust: `InvalidInput`).
- **The lint rules.** `scripts/lint.sh` lets `Leangrep/Os/IO.lean` use `@[extern]` and `opaque`
  (its externs have no Lean body: nothing in pure Lean lists a directory by bytes). Every other
  file stays under the old rules, so the pure core still has no FFI.
- **What P11.15c wired (session 115).** Every caller that stats, resolves or reads a path goes
  through `Os.IO`, the walker's included, since a path may now hold an escape, and a *valid* name
  holding U+10FFFF is one (Lean's `readDir` gives it as the one character; `Walkdir.push`
  turns it into the OS string, four escapes, and a consumer that sent it to the standard library
  or to `toUTF8` would use the byte 0xFF or four wrong bytes: the first version of this task did,
  and glob, `.gitignore`, `--max-filesize`, `-L` and ignore-file reads failed on such a name until
  they were routed: `Globset.Candidate.new` is `Os.encode`; `skipFilesize`, `pathEquals`,
  `stdoutHandle`, `checkLoop` and the `FileSystem IO` instance of `Ignore/IO/Dir.lean` use
  `Os.IO`). The callers that take a path an argument names: `Searcher.searchPath` and `Cli.patternsFromPath`, `Config.parse` and
  `GitignoreBuilder.addPath` (which `--ignore-file` reaches) through `openRead`;
  `Walkdir.DirEntry.fromPath` (an entry's `lstat` or `stat`, for the root and for every child),
  `Walkdir`'s root-link `stat`, `walkdirIsDir`, `Walk.next`'s `is_dir` and `build`'s `is_file`,
  `HiArgs`' `is_one_file` and the mtime of `--sort modified`, and `Haystack.isDir` through
  `metadata`, `symlinkMetadata` or the new `Os.IO.isDir` (`Path::is_dir`). A name is read from
  an environment variable by `Os.IO.getEnvOs` (the first `NAME=` entry of `/proc/self/environ`
  by the pure `Os.environLookup`, `decode`d; `IO.getEnv`'s value `decode`d when that file cannot
  be read), used for `RIPGREP_CONFIG_PATH` here, and from P11.15d on for `HOME`,
  `XDG_CONFIG_HOME`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM` and `PWD` too (see the P11.15d bullet).
  `Walkdir.push` chose, in P11.15c, between the shim (a directory whose path has an escape
  character; names only, types from `lstat`) and Lean's `readDir` (any other, whose names it made
  OS strings): Lean's `readDir` cannot open such a root (D-028). P11.15d made it uniform; see the
  next bullet.
- **What P11.15d changed (session 116).**
  - *Listing.* `Walkdir.push` lists every directory with `Os.IO.readDirEntries`: the names as
    bytes, and the file type of each entry from `d_type` (no `lstat` per entry; the root and a
    followed link are still `lstat`ed and `stat`ed by `DirEntry.fromPath`). Lean's `readDir` is
    no longer called anywhere.
  - *`DT_UNKNOWN`, the known limit of P11.15b, is gone.* The shim no longer calls `fstatat`: it
    reports kind 4 for a `d_type` of `DT_UNKNOWN`, and `Os.IO.resolveEntries` `lstat`s that entry in
    Lean (`symlinkMetadata`). If that fails, the entry is an `Except` error of its own and the walk
    goes on, as walkdir's `DirEntry::from_entry` does (`dent.rs:206-208`); `Os.IO.readDir` (the
    version that returns types only) fails on the first such entry, the one place that still fails
    whole, and nothing in the port calls it but the tests. The Lean side is tested with
    hand-built kind-4 entries (existing, a link, a vanished name), and the shim's part by forcing
    kind 4 for every entry and running the suites and every case file unchanged. The old branch
    could not report a failure without writing an `IO.Error` in C.
  - *Order.* A name's order is that of its bytes (`Os.cmp`), in `sort_by_file_name` and in
    `pathCmp`: not `String`'s order once an escape is involved.
  - *Other strings that name a path.* `Os.IO.currentDirOs` (`std::env::current_dir`: resolve
    `/proc/self/cwd` through the shim, `IO.currentDir` when that fails) replaces the lossy
    `IO.currentDir` in `HiArgs.currentDir`, `WalkConfig.build` and `Gitignore.global`: a working
    directory with a byte that is not UTF-8 or a valid U+10FFFF in its name, a global gitignore
    rooted there and an absolute path given to rg differed from rg (rg ignored the file the
    port listed; found by a probe, case file `later-nonutf8.sh`). `HOME`, `XDG_CONFIG_HOME`,
    `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM` and `PWD` are read by `getEnvOs`; git's configuration
    files and the `core.excludesFile` check are read and stat'ed through `Os.IO`; a
    `core.excludesFile` value must be UTF-8 (Rust's `from_utf8`) and is made an OS string, and
    `expand_tilde` takes `$HOME`'s lossy text (Rust's `to_string_lossy`). Files outside the plan's
    list for this task were edited for these (`Os.lean`, `Os/IO.lean`, `c/leangrep_os.c`,
    `Ignore/Gitignore.lean`, `Ignore/IO/Gitignore.lean`, `Core/Flags/HiArgs.lean` for `currentDir`);
    PLAN.md's note for P11.15d lists them.
  - *A linked worktree's `.git` file.* `firstLine` of `Ignore/Dir.lean` (the first line of `.git`
    and of `commondir`, which `resolve_git_commondir` uses as paths) returns an OS string
    (`Os.decode` of the validated bytes): a valid U+10FFFF in the git directory's name was the byte
    0xFF, and its `info/exclude` was never read.
  - *The running executable.* `SortMode::supported` reads `/proc/self/exe` through `Os.IO.metadata`
    (`IO.appPath` is lossy: `--sort modified` failed for a binary at a path that is not UTF-8,
    where rg sorts), `Core/Flags/LowArgs.lean`.
- **What P12R.2a added (session 135): short reads of stdin.** Lean's stream reads through
  `fread`, which waits for the whole count or the end of the input, so a search of a pipe held
  open never ended, even after `-q` had its match. `Searcher.Stdin` (Rust's 8 KiB `BufReader`,
  kept as it was) now fills from `Os.IO.readStdin`: `read(2)` of descriptor 0 through the shim.
  Only when `Cli.sanitizeStandardFds` found descriptor 0 inherited does it read the descriptor
  (`Os.IO.stdinRaw`, off by default); when stdin was closed at start the runtime owns
  descriptor 0, and it reads the `/dev/null` stream put in its place. `Cli.patternsFromStdin`
  still reads the stream to the end (P12R.2d moves it); it leaves nothing buffered there, so
  the descriptor's bytes have one owner.
- **What P12R.2d added (session 138): `-f` reads by `read(2)` too.** `Cli.patternsFromStdin`
  reads `Os.IO.readStdin` and `Cli.patternsFromPath` reads `Os.IO.withReadFd` (shim `open`,
  `read`, `close`), 64 KiB at a time, into `PatternReader`, which validates each complete line at
  once. Nothing is left buffered in a stream, so the descriptor's bytes still have one owner; a
  read that succeeds runs to the end of the input, and a bad line stops it early, where rg exits
  2 too.
  `leangrep_os_read` raises its errors without a file name.

### D-031 The lazy DFA: what is ported, what is kept exactly, what differs

Made in session 149 (planning) from the user's request (A-21, which accepts PR-11 option A).
It amends D-006 and D-024. Every fact below was read in `reference/regex-automata-0.4.15`
(`src/hybrid/`, `src/meta/wrappers.rs`, `src/meta/strategy.rs`, `tests/hybrid/`) or measured
with a throwaway Lean program over `Util/Determinize.lean` (not kept).

- **Ported** (PLAN.md Phase 17): `hybrid/id.rs`, `error.rs`, `dfa.rs`, `search.rs`,
  `regex.rs` as `Leangrep/RegexAutomata/Hybrid/{Id,Error,Dfa,Search,Regex}.lean`, and in
  `meta` the `Hybrid` wrapper and `Core`'s use of it. rg reaches the lazy DFA only through
  `meta::Regex` (grep-regex and globset both build one), so "the lazy DFA ripgrep uses" is
  the engine and that wrapper.
- **The tasks are cut by what can be tested,** as Phase 16 was, not into PR-11's forward and
  reverse halves: the builder against the reference's minimum cache capacities (P17.1), the
  cache against the reference's state IDs (P17.2), the searches against the dense DFA of
  Phase 16 and Rust's own tests (P17.3), the two-DFA regex on the regex suite (P17.4), then
  `meta` (P17.5). A forward-only `meta` would need a second search path for match starts
  that Rust does not have.
- **Kept exactly as Rust has them,** because IDs and limits are compared:
  - a `LazyStateID` is the state's offset in the transition table (index times the stride,
    a power of two) with the tag bits unknown, dead, quit, start, match from bit 31 down;
  - the sentinels unknown, dead and quit at offsets 0, one stride and two strides, all
    three the dead state, only the dead one in the state map;
  - states numbered in the order searches reach them; quit transitions written when a
    state is added;
  - the minimum cache capacity and the memory count, with the sizes of the 64-bit reference
    build as constants (a `LazyStateID` and an NFA `StateID` 4 bytes, a `State` 16);
  - when the cache is cleared, what is saved across a clear, and when a search gives up
    (`minimum_cache_clear_count`, `minimum_bytes_per_state`, the bytes-searched bookkeeping
    and the places the search loop updates it);
  - the configuration `meta` gives it (`wrappers.rs:558-587`): starts for each pattern, the
    Unicode word boundary heuristic, 3 clears, 10 bytes per state, the capacity from
    `hybrid_cache_capacity` (rg: `--dfa-size-limit`, 1,000 MiB by default; globset: 10 MiB).
- **The memory count is Rust's, except for one term.** `Cache::memory_usage` adds
  `stack.capacity()` times 4 (`hybrid/dfa.rs:2021-2038`), `Vec`'s capacity, which only grows. P17.2
  left it out (the port's stack is empty between calls: an approximation that D-024 had made
  for `determinize_size_limit`), and P17.3 measured what that costs; **P17.3b (PR-13, accepted
  as A-23) models it**: `Util.Determinize.Stack` is the stack with the capacity a `Vec` would
  have after the same `push`es and `extend`s (std's `RawVec::grow_amortized`: a full `Vec`
  doubles, an empty one gets 4, `extend` of a `TrustedLen` iterator reserves its length, so the
  capacity is not always a power of two: 13 for a 13-way union), and the cache keeps it
  (`Cache.stackCapacity`, 0 when new, kept by a clear and by `reset`, as Rust's `stack` is).
  The rule is checked against a real `Vec` (`stack.jsonl`, 430 operation sequences) and by the
  searches below. The one term left out is the scratch state builder's capacity: it is 0 in
  Rust whenever the sum is compared with the limit (the builder is taken out of the cache first,
  `get_state_builder`, `:2655`; the checks at `:2146`, `:2290`), and appears only in a reading of
  `memory_usage` after a search (the oracle's `mem` field), which no test compares.
  **What it came to, in order** (session 152). P17.3 against 3,848 of Rust's own searches
  (`hybrid-search.jsonl`): `too_many_cache_resets_cause_quit` gave up at Rust's offsets, 24, 2,
  26 and 13, exactly; 3,706 records agreed on every answer and clear count; the other 142, all
  with a give-up policy, differed in where a search gives up (or whether a clear is allowed),
  and every one agreed once the port's capacity was lowered by exactly 16 bytes, `Vec`'s first
  capacity for four 4-byte IDs (the test then accepted that and nothing else). P17.3b: with the
  stack modelled **every record agrees, 5,818 records and 62,894 searches, with no allowance**,
  including 1,970 records that sweep the cache capacity over patterns whose closures drive the
  stack to 13, 20, 30, 38, 60, 100 and 118 elements, and the 99 walks of `hybrid-walk.jsonl`
  whose cache cleared or gave up now agree ID for ID, where P17.2 compared their kinds only.
  A wrong growth rule fails them: doubling only 200 records, power-of-two rounding (PR-13's
  first wording, wrong) 149, an exact fit with no doubling 129, no stack term 597.
- **The prefilter branches of the search are ported** (`hybrid/search.rs:72-84`, `:233-262`,
  `prefilter_restart`), unlike the dense search's. Rust hands `Core`'s prefilter to the lazy
  DFA and specialises its start states; without that the cases that run on a prefilter and
  the PikeVM today (0.08 to 0.18 s) would walk every byte in the DFA.
- **`Input.haystackStart`** (the port's window, P12.8b) is honoured as in `Dfa/Search.lean`:
  no look-behind byte at the window's start, the end of input of a reverse search at it.
- **Not ported, and why:**
  - the overlapping searches and `try_which_overlapping_matches`, as for the PikeVM and
    the dense DFA: rg's one use is globset's regex set, which the port matches one glob at
    a time (Performance note "Walker stats");
  - `meta`'s dense DFA wrapper (`wrappers::DFA`). rg builds a dense DFA when the NFA has at
    most 1,000 states and the DFA fits a quarter of its 1 MiB limit (`wrappers.rs:851-867`),
    and then leaves the lazy DFA out (`strategy.rs:526-531`). The port gives those regexes the lazy DFA. Both fall back to the
    same engine on a quit, so the results are the same; PR-11 option B has the numbers
    (a dense build can take longer than the search it serves);
  - `ReverseHybrid`, `meta/stopat.rs` and `meta/limited.rs`: their only callers are
    `ReverseSuffix` and `ReverseInner` (`strategy.rs:1229-1289`, `:1651-1732`), which stay
    skipped (D-006, D-022);
  - the suite test `nfa_shrink` (`range_trie.rs`, D-024) and `quit_panics` (a Rust setter
    panic; the Lean configuration is a structure).
- **Output does not change.** Every search the lazy DFA answers is one the PikeVM would
  answer the same way (the regex suite checks each engine against the same expectations),
  and the fallback takes the rest. `--dfa-size-limit` gets its meaning back (SCOPE.md): it
  sizes the cache, and a value below the minimum makes `meta` go on without the lazy DFA, as
  in rg (`wrappers.rs:588-596`).
- **Unicode word boundaries.** The lazy DFA quits at the first byte from 0x80 when the
  pattern has a Unicode `\b` (`-w` included), and the search starts again on the PikeVM, as
  in rg. Session 147 counted 57 of the bench tree's 817 files with such bytes.
- **The cache's lifetime** (PR-12; open when this was written, decided by A-22: option A). Rust keeps the caches of a
  `meta::Regex` in a pool inside it (`meta/regex.rs:251`), so the DFA one search builds
  serves the next. The port's plain searches make a new cache each (`Meta/Regex.lean`), and
  `Matcher`'s methods are pure, so nothing carries a cache from one call to the next.
  Measured in session 149 on `.lake/bench/one.txt` (15.6 MB, 797,435 lines), a bare walk of
  the lazy table (no match handling), the cache dropped every N bytes:

  | Pattern (NFA states) | kept | 64 KiB (a searcher buffer) | 19 KB (a tree file) | 4 KiB | 256 | 20 (a line) |
  |---|---|---|---|---|---|---|
  | five words `\w{5}\s+...` (7,945) | 0.157 s, 518 transitions, 77 states | 0.274 s | 0.362 s | 0.665 s | 4.06 s | 28.9 s |
  | `\w+\s+Error\s+\w+` (660) | 0.162 s, 4,733 transitions, 197 states | 0.256 s | - | - | - | 9.69 s |
  | `\p{Greek}` (25) | 0.161 s, 120 transitions, 7 states | 0.167 s | - | - | - | 1.84 s |

  (`\s` written `[\s--\n]`, as in session 147.) So a cache per call is enough when calls
  are long (the searcher's fast path makes one per buffer and one per matching line: 17
  lines match the five-word pattern, 2,897 match `\p{Greek}`), and costs up to 37 µs a call
  when they are short, more than the PikeVM's whole search of the same bytes (2.7 s for the
  file). The bench has such cases: `one_every_line` (`-c ''`: no prefilter is built for an
  empty needle, so it runs on `Core`, one call per line, 797,435 of them) and
  `one_surrounding_words` (3,853 lines hold `Error` and are confirmed one by one). P17.5
  wires the lazy DFA and may not make a case slower; P17.6a and P17.6b are the cache that
  outlives a call and come first (A-22). What stays on a cache per call is globset's regex
  strategy, one search per path through its own contract; if that slows a `walk_*` case,
  globset builds its regexes with `hybrid` off, a difference from rg (whose globset has the
  lazy DFA) that changes no result.
- **PR-11's figures are replaced by these.** Its "about 0.5 s" came from one scan of a dense
  DFA built beforehand; its "no `Api.lean` change" holds for a cache per call only.
- **`Api.lean` files.** P17.1 to P17.5 change none (P17.5 edits three doc comments in
  `RegexAutomata/Api.lean`: the fields `hybrid`, `hybridCacheCapacity` and `byteClasses`
  stop being ignored). P17.6a and P17.6b change the `Matcher` class, `Searcher/Api.lean`
  and `Printer/Api.lean` (PR-12, accepted as A-22).

## 3. Proposals and open questions

### Answers from the user (2026-11-17)

- **A-1 (D-001).** Port tag 15.2.0. No problem.
- **A-2 (D-004).** Lean v4.35.0 is fine.
- **A-3 (D-015).** Yes: stdout and exit code exact, stderr only present or absent. Our own
  text for `--help`, and for `--version` as well.
- **A-4 (D-017).** UTF-8 only for now. UTF-16 BOM support can be added later.
- **A-5 (D-019).** Commit directly to `main` for now. This may change once there is something
  running; the user will say when to branch.
- **A-6 (SCOPE.md).** SCOPE.md is fine for a starting build.
- **A-7 (D-014).** Linux only for now.
- **A-8 (D-008).** Yes, non-UTF-8 file names may be unsupported for now. Add that later, once
  there is a starting executable.

### Answers from the user (2026-11-18)

- **A-9 (Q-10, PR-1).** Neither as proposed: keep `compile_non_binary_union`,
  `compile_yes_reverse_unanchored_prefix_with_start_anchor` and
  `compile_no_reverse_unanchored_prefix_with_end_anchor` as **skipped** tests (counted and
  named in `automata-nfa`, not deleted), and port the reverse compiler path after the first
  usable version (P9.5). PLAN.md P3.6b moved to P11.16.
- **A-10 (review of phases 1 to 10, session 65).** Fix every finding of the review before
  Phase 11: the bugs a user can see, the differences from rg that are not recorded, the spec
  gaps, the breaches of CLAUDE.md, the missing `ponytail:` markers and imports, the suite
  names and the code smells. PLAN.md Phase 10R holds the tasks. Changes made with it in
  session 65 as consequences (the user may still overrule them):
  - SCOPE.md moves "Skipping a file that is rg's own stdout" and "Graceful exit on a closed
    pipe" from later to core. The first is already live (P8.5 ported it early) and is the
    cause of the dangling-symlink bug; the second is the cause of the broken-pipe bug.
  - The other later-tier walker options P8.5 ported early (link following, loop check,
    sorting, `max_filesize`) stay; their flags remain rejected until P11.9. So P8.5 ported
    five later-tier options without a proposal (PLAN.md P8.5 note, session 52). Four stay
    as library code that no flag reaches until P11.9, tested in suite `walk`
    (`max_filesize`, `symlinks`, `first_path_not_symlink`, `symlink_loop`, and a check of
    sorted order); the fifth, `skip_stdout`, is the one moved to core above. (Recorded in
    session 73, P10R.8.)
  - Done-when lines that sessions reinterpreted without a proposal (P5.7, P7.2) are amended
    by P10R.8 instead of being reopened.

### Answers from the user (2026-11-19)

- **A-11 (PR-2).** Option A: add `[Matcher.Captures Caps]` to `sinkImpl` in
  `Printer/Api.lean`.
- **A-12 (D-006, Q-12, PR-3; session 80, a planning session).** New phases, in the user's
  words: "1. Reverse NFA (P11.16, already planned, but without proper description of the
  task) 2. Byte classes, determinization and the sparse DFA search. That unblocks P11.4b
  with exact graphemes early. 3. Dense DFA build and minimization." And: "Do not guess how
  to implement them, always check against the reference before proposing how to implement."
  They are PLAN.md Phases 14 to 16, and D-024 records what was checked.
  - Session 80 reads the second item as the answer to Q-12: "exact graphemes" through "the
    sparse DFA search" is PR-3's option A, reading bstr's own DFA. Option B cannot be exact
    (D-024). This was a reading, not a quotation; the user confirmed it (A-13).
  - The order of these phases against the rest of Phase 11 was not said: Q-13, answered by
    A-13.
- **A-13 (Q-13, Q-12, D-024; session 80, after the plan was shown).**
  - Q-13: yes, the three phases stay before the remaining Phase 11 flags.
  - Q-12: "PR-3 option A is fine." A-12's reading stands.
  - The three tasks added beyond the user's list (P14.2, P15.5 as its own task, P16.4):
    "great, fix them whenever possible." They stay in the plan and are done in their turn.
- **A-14 (session 96, a planning session).** In the user's words: "update the .md files to
  include new phases, properly specified, that include: 1. P11.5 - search options 2. P11.6 -
  multi-line A: searcher 3. P11.7 - multi-line B: printer and flags 4. P11.8 - JSON and
  stats." And again: "Do not guess how to implement them, always check against the
  reference before proposing how to implement." PLAN.md specifies the four tasks under
  their ids (P11.8 as P11.8a and P11.8b), in the order the user gave, which is already their
  file order; D-025 records what was checked. One point needs the user: PR-4 (Q-14).
- **A-15 (Q-14, PR-4; session 96, after the plan was written).** Option A: the printer's
  sinks read a clock through a monad class; `sinkImpl` gains the binder. D-005 has the
  bullet.
- **A-16 (session 102, a planning session).** In the user's words: "update the .md files to
  include new phases, properly specified, that includes P11.9 until P11.13", and again: "Do
  not guess how to implement them, always check against the reference before proposing how to
  implement." P11.14 and P11.15 were out of the request and are unchanged. PLAN.md specifies
  the five tasks as seven (P11.9a, P11.9b, P11.10, P11.11a, P11.11b, P11.12, P11.13; rule 7),
  with a "Parallelism" table for running them in separate worktrees; D-027 records what was
  read and seen. Nothing in them waits for the user: Q-15 asks about an extension only.
  The same request says the tasks will be run by implementer agents in separate git
  worktrees branched from the committed `main`: the branching D-019 left to the user (D-019
  amended).

### Answers from the user (2026-11-20)

- **A-17 (session 110, a planning session).** In the user's words, relayed by the coordinator
  of an orchestrated run: "This session is another planning only session. I want you to
  update the .md files to include new phases, properly specified, that includes P11.14 until
  P11.16", and again: "Do not guess how to implement them, always check against the reference
  before proposing how to implement." The coordinator added: P11.16 already moved
  to P14.1 and is done, so no new P11.16; P11.15 needs an FFI-policy decision that only the
  user can make, so write the proposal and the open question and do not decide it; the tasks
  will be run by implementer agents, one per task, possibly in separate worktrees. PLAN.md
  specifies P11.14 as P11.14a and P11.14b, and P11.15 as P11.15a to P11.15d (or one task under
  option C); D-028 records what was read and seen; PR-6 and Q-16 hold the FFI question. D-002
  is amended (three crates fetched) and D-017 points to the new tasks.
- **A-18 (session 113, P11.15a; Q-16, PR-6).** The user's answer to Q-16, relayed by the
  coordinator of an orchestrated run: part 1, **option A, the small C shim**, outside the pure
  core and used only by the I/O modules; part 2, **2a, `String` paths with the round-tripping
  escape** (a byte that is not part of valid UTF-8 is the character U+10FF00 + the byte, so
  U+10FF80 to U+10FFFF), with no `Api.lean` changes. P11.15a applied it: part 1's FFI policy has
  its exception (an amendment under it), D-008 is amended, PR-6 is accepted and Q-16 is closed;
  PR-6's text of option A and of part 2a is the specification of P11.15b to P11.15d, which
  follow in order. D-030 stays unused (PR-6 says all that was decided).

- **A-19 (session 121, PR-7 and PR-8).** The user approved the Phase 12 measurement and
  acceptance criteria and the searcher haystack-window proposal. The revised PLAN.md
  criteria apply. P12.8 will remeasure dense searches and prototype the bounded view if
  repeated copying remains a major cost, using the compatibility and parity checks in PR-8.
- **A-20 (session 129, after P12.8b; Q-11, Q-15, Q-17, Q-18).** In the user's words: "on
  PR-9/Q-17 - yes it makes sense. make sure create a new part of the plan in P12.10. on Q-18 -
  sure go ahead and use the proposed solution on Q-15 - we can use the proposed solution as
  well. on Q-11, sure we can accept empty/none as values in the --hyperlink-format tags."
  - Q-17: PR-9 option A is accepted (aho-corasick's packed Rabin-Karp as a prefilter
    `Choice`, P12.11). "A new part of the plan in P12.10" is read as: P12.10 splits into
    P12.10a (the strategies, prefixes and suffixes by a loop) and P12.10b, after P12.11,
    which puts globset's prefix and suffix strategies on P12.11's module.
  - Q-18: PR-10 is accepted (`DirApi.addParents` threads the parents' matcher map; P12.13).
  - Q-15: PR-5 option A is accepted (a logging facade below the crates; P11.18).
  - Q-11: `--hyperlink-format` with an empty value or `none` is accepted and changes nothing
    (hyperlinks stay off); any other value is still rejected as skip tier (SCOPE.md; P11.17).
    rg 15.2.0, seen in session 129: `--hyperlink-format=` and `none` print as without the
    flag and exit 0; `None` is an error (aliases are case sensitive).
    Session 131 (P11.17 done): rg 15.2.0 also accepts `default` (exit 0). Its output is the
    same as without the flag unless colour is on and a path is printed (then an OSC 8
    hyperlink). The port rejects it, so a configuration file holding
    `--hyperlink-format=default` makes the port exit 2 where rg works: TESTING.md's known
    divergences, and Q-19.

### Answers from the user (2026-11-23)

- **A-21 (PR-11; session 149, a planning session).** In the user's words: "This session is
  another planning only session. I want to port the lazy DFA ripgrep uses into leangrep. I
  want you to explore the implementation to understand how it works, then create the plan
  phases in PLAN.md with proper description for each task." And again: "Do not guess how to
  implement them, always check against the reference before proposing how to implement."
  PLAN.md Phase 17 holds the tasks and D-031 what was read and measured. Session 149's
  readings, not quotations (the user may overrule them):
  - This accepts PR-11 option A. The dense DFA in `meta` (option B) is not asked for and
    stays out.
  - "The lazy DFA ripgrep uses" is `hybrid/` and its place in `meta`'s `Core`, since rg
    searches through `meta::Regex` only. P17.5 (the wiring) is part of the request.
  - PR-11 sketched a forward stage and a reverse stage; the tasks are cut by what can be
    tested instead (D-031).
  - P17.6 (a cache that outlives one search) is added beyond the request, because the
    measurements say the port needs it for what Rust's cache pool gives; it changes
    contracts, so it is a proposal (PR-12) and a question (Q-20). Answered the same
    session: A-22.
- **A-22 (Q-20, PR-12; session 149, after the plan was shown).** In the user's words: "ok
  about PR-12/Q-20 - lets go with the proposed route." Read as PR-12 option A, the one the
  proposal recommends: the matcher's cache is threaded through the searcher and the
  printers; the `Matcher` class, `Searcher/Api.lean` and `Printer/Api.lean` change as PR-12
  lists. Consequences written the same session: P17.6 is two tasks (P17.6a the class and
  grep-regex, P17.6b the searcher, the printers and the worker; rule 7) and stands before
  P17.5 in PLAN.md; P17.5 depends on P17.6b and loses its cache-per-call provisions; D-005
  has the bullet. Globset's per-path regex searches stay outside (PR-12 said so); if they
  slow a `walk_*` case in P17.5, globset's regexes keep `hybrid` off (D-031).
- **A-23 (PR-13; session 152, after P17.3).** In the user's words: "I approve opition A for
  PR-13." PR-13 option A: the lazy DFA's memory count models the determinizer's stack `Vec`
  (its capacity, with `Vec`'s growth rule, kept for the life of the cache and by `reset`). D-031
  is amended; PLAN.md P17.3b is the task. Read, not quoted: the proposal's "rounded up to a power
  of two" was an approximation of `Vec`'s growth (a `Vec::extend` of a known length reserves
  exactly that many, so the capacity is not always a power of two); the task follows the std
  rule, and the 16-byte allowance of P17.3's test goes.
- **A-24 (PR-14, Q-22; session 158, after the roadmap was shown).** In the user's words: "ok I
  like this, lets add it to the PLAN.md file so we can implement the theorems in separate
  sessions. Make sure to be descriptive enough so another (weaker) agent can implement the phases
  correctly." Read as PR-14 accepted: the ranked candidates, the first project (the packed
  multi-needle search), the milestones, and what PR-14 listed under "What needs the user's word":
  a proof library in this repository, making the `partial def`s on a proof's path total and
  dropping `private` from the helpers a proof must name, and a multi-needle scan that is not
  Rust's. PLAN.md Phase 13 is written from it (P13.1 to P13.16). Part 1's "no proofs for now" is
  reopened and D-020 amended.
  - **My reading, not the user's words:** Q-22 (a proof library without Mathlib) is answered yes,
    because PR-14's "Where" said exactly that and was accepted whole. **Q-21 (may `memchr` call
    libc's) is not answered** by these words; it stays open, and P13.12 waits for it.
  - Decided while planning, and different from PR-14's text: (1) `LeangrepProofs` is a default
    target, so `lake build` checks the proofs and there is no fifth command; (2) the skip scan
    verifies a candidate by its window hash when the hash length is at most 8 and needle by
    needle otherwise, and is not built for more than 64 needles: the first form (always by hash)
    lost on long needles of common bytes, this one does not (session 158, continued: 79.3 ms
    against the rolling scan's 77.4 on that set, 6.7 to 26.6 ms against 75 to 96 on the others);
    (3) candidates 3, 4, 5 and 7 each open with a task that proves one named lemma and writes the
    tasks after it, because their statements elaborate but have not been run against the code;
    (4) Two-Way's correctness, the lazy DFA against the PikeVM, the glob translator and the block
    sink are not planned (PLAN.md says why).
  - **Amended in session 180 (P13.14, P13.32).** PR-14's text for the lazy DFA's scan loop (candidate 4) says "`USize` indices and
    inlined lookups". PLAN.md P13.32 prints inlined lookups with `Nat` indices: measured on `tree_unicode_greek`, `tree_no_literal` and
    `one_no_literal`, a variant with `USize` `pos` and `stop` was no faster (77 / 132 / 104 ms against 78 / 132 / 105), and the
    `Nat` form's equality proof needs no `hay.size < USize.size`. The accepted parts (the loop made total, a faster form proved
    equal to it) are unchanged.
- **A-25 (PR-15; Q-23, Q-24, Q-25; session 159, after the roadmap was shown).** In the user's
  words, one line for each question: "Q-23 - keep the negation"; "Q-24 - we may use bv_decide
  for now, but lets make sure to add a step later to remove it and prove by hand"; "Q-25 - yes,
  we want it optimized as much as possible as long as it still returns the correct values for
  any search".
  - **Q-23.** The port keeps rg's negation of a Unicode class across the surrogate gap
    (`[^\x{D7FF}\x{E000}]` matches both characters, as in rg 15.2.0: D-010). The theorem is
    PR-15's `memU_negate`, which states the exception; `testdata/diff/classes.sh` (PLAN.md
    P13.16) pins the behaviour, so a later "fix" on either side fails a test.
  - **Q-24.** Phase 13 rule 5 has one exception until P13.21: `bv_decide` in the one module
    `LeangrepProofs/BitMask.lean`, whose lemmas' own axioms a guard may list. It comes from the
    toolchain (`Std.Tactic.BVDecide`): no Lake dependency, so D-020 stands. PLAN.md P13.21 is the
    step the user asked for: every such lemma proved by hand, every guard back to three axioms.
  - **Q-25.** `GlobSet` gets the three strategies that are not Rust's (a rule 5 deviation,
    logged where P13.20 says). **What meets the condition "the correct values for any search",
    and what does not**: each strategy's claim is proved against `Matches`, the meaning of the
    tokens, before any search uses it (P13.19 stands before P13.20), for every path; `Matches`
    is run against Rust globset's recorded answers and against the glob's regex (0 differences
    in 113,560 and in 2,004,288 comparisons of the suite check); the glob set is tested against
    one regex per glob, and the binary against rg on a case file of rules that hit
    (`testdata/diff/globsets.sh`, 32 cases). That the glob's regex, run by the regex engine,
    decides `Matches` is **tested, not proved**: proving it needs a semantics of the regex
    engine, which Phase 13 does not plan. And when the strategies ship (P13.20), the proofs
    cover what each shape means (P13.19) and that `prefixIds` and `suffixIds` return every
    needle (P13.5, which P13.20 depends on); the glob set's bookkeeping (`GlobSet.new` filing
    each glob under its strategy, the `lits[id]` lookup, the sort and the removal of repeats)
    is tested then and proved only by the tasks P13.15 writes. So the guarantee is a proof up
    to the regex link, and, until those tasks are done, up to the set's bookkeeping too.
  - **My readings, not the user's words.** (1) The three answers accept PR-15 whole: its
    corrected statements replace those printed in P13.15 and P13.16, and its first milestone
    is planned. (2) "Optimized as much as possible" is read as the three strategies PR-15
    proposed and measured, not as leave to add others. One more is in sight and would be a new
    proposal: a file type's glob, `*.rs` under `literalSeparator`, is `requiredExtension`, so
    `-t` runs a regex for every file with a listed extension.
  - Decided while planning, and different from PR-15's text: (1) the strategies read
    `Pathutil.lastComponent`, not `Candidate.basename`. The prototype used the basename, which
    is empty for a path ending in `..`, and would have added a difference from the glob's regex
    that is the port's own; with `lastComponent` the three agree with the regex on every path
    (0 of 11,096, 13,870 and 45,771 claims, such paths included). (2) The milestone is four
    tasks in the order semantics, extractors with their lemmas, the extractors' statements,
    use: nothing is used before it is proved, as P13.6 to P13.8 do for the skip scan. (3) The
    runnable semantics `matchesB` is one text pasted into the suite and into the proof library,
    and `scripts/lint.sh` compares the copies, because `Tests` does not import the proofs.
    (4) File position: P13.17 to P13.20 stand after P13.12 and before P13.13, that is after the
    two milestones accepted with PR-14 and before its opening tasks. (5) The measured case
    time replaces PR-15's hypothesis of about 20 ms: `walk_ignore_rules` 3,867 to 49 ms (rg
    29), the rest being the start-up cost of 200 regexes (PROGRESS.md session 159). (6) Two
    statements changed form, and **PLAN.md's text supersedes PR-15's**: `matchesCandidate_spec`
    takes `UsesRegex` (the strategies that run a regex, P13.20's `component` among them) where
    PR-15 lists two strategies; and `Matches` uses the program `classHasB` for a class, where
    PR-15 had a separate `ClassHas`.

### Answers from the user (2026-11-24)

- **A-26 (Q-21, Q-26, Q-27, Q-28; session 195, in reply to the coordinator's report).** In the
  user's words: "ok on the open questions:", and one line for each question:
  - "Q-21: yes you may use SIMD for Memchr.memchr and its five siblings. Lets try to not break
    any theorems though"
  - "Q-26: yes we may use matches instead of =="
  - "Q-27: yes, you may add the hypothesis"
  - "Q-28: will this hinder performance in any way? what would it take to build the lemmas about
    Array.qsort instead of using Array.mergesort?"
  - **My readings, not the user's words.**
    - **Q-21: answered yes; P13.12 may proceed.** The FFI policy's own terms apply
      (`@[extern]` in `Leangrep/Memchr.lean` with the Lean body kept as the definition: CLAUDE.md
      allows exactly that). So every theorem of `LeangrepProofs` that names these functions
      (P13.9's eight, P13.10, P13.11, P13.13 and P13.22 to P13.29) stays about the same
      definitions and keeps compiling unchanged: that is how "not break any theorems" is met, and
      PLAN.md P13.12's "done when" says so (`lake build`, and `git diff --stat LeangrepProofs`
      empty). What is then **tested and not proved**: that the C code returns what the Lean body
      returns (differential tests, as P13.12 says). The answer allows SIMD for all six functions
      (`memchr`, `memchr2`, `memchr3`, `memrchr`, `memrchr2`, `memrchr3`); it is a permission,
      not a requirement to hand-write SIMD where libc has none. P13.12 keeps its scope (`memchr`
      and `memrchr` through libc); the four others are a new task, P13.12b, which measures first
      and is dropped if no benchmark case gains.
    - **Q-26: answered yes, PR-16 option A.** The guards of `Glob.basenameTokens` and of the three
      P13.18 extractors compare with `matches` (`x matches some Token.recursivePrefix`), not `==`.
      `Glob.ext` and `Glob.suffix` stay as they are (PR-16: no proof needs them yet).
    - **Q-27: answered yes, PR-17 option A,** with `hTW` in the form P13.26 and P13.27 print (for
      every haystack, `start` and `stop`). PR-17 said the pointwise form was a weaker hypothesis
      and that the user may pick; "you may add the hypothesis" is read as the printed form, the
      one the suite runs and P13.25 states.
    - **Q-28: not answered.** The user asked two questions back (quoted above). It stays open;
      PR-18 has an addendum, "Session 195: the user's questions, and the coordinator's
      measurements", that answers both and adds a third route (option D). P13.33, P13.34 and
      P13.40 keep waiting (until A-27, below).
- **A-27 (Q-28, PR-18; session 195, continued, after the coordinator's answer to the two questions of A-26).** In the user's
  words: "lets swap to mergeSort, but make sure to run the full benchmark suite before and after the change for 5 times. Take the
  mean value of those 5 times and not the best or worse one this time. Make sure to display the full table afterwards so we can
  compare both approaches while also seeing how far off we currently are from ripgrep/grep"
  - **My readings, not the user's words.**
    - PR-18 **option A is accepted**: `IntervalSet.canonicalize` sorts with `Array.mergeSort` and the comparator
      `fun a b => !Interval.lt b a` in place of `Array.qsort Interval.lt` (the one-line swap PLAN.md P13.33 prints). Q-28 is
      answered; P13.33, P13.34 and P13.40 no longer wait.
    - "The full benchmark suite" is every case of `scripts/bench.sh` (47 today), with GNU grep beside rg (`-g`): five runs of each
      binary (`-n 5`), compared on the **mean** of the five runs, not the best. "This time" is read as: this change only. Phase 13
      rule 7 (best of five, 8%) is unchanged for other tasks; P13.33's gate carries the user's condition instead.
    - The full table (every case: rg, GNU grep in the two locales, leangrep before and after, the change, and leangrep against rg
      and grep) is shown to the user when the change is made, and kept in PROGRESS.md. The tool that prints it, `mean_table.py`,
      lives outside the repository (`/home/semar/.cache/leangrep-baselines/phase13-orca/`); PLAN.md P13.33 says how it is run.
    - With A-27 the open questions are Q-19 only, and nothing of Phase 13 waits for the user.
- **A-28 (A-26's Q-26 for `Glob.ext` and `Glob.suffix`; Q-29, PR-19; session 212, in reply to the coordinator's question on both).** The coordinator
  asked whether A-26's "use matches instead of ==" covers `Glob.ext` and `Glob.suffix` (PR-16 deferred them; P13.46 and P13.49 make that change), and
  Q-29 (PR-19: `Array.mergeSort` in `GlobSet.matchesCandidate`). In the user's words (2026-11-24): "ok lets finish the proofs for now. You can use
  matches in Glob.ext and Glob.suffix and we can use mergeSort in matchesCandidate as well as long as it doesn't mess with performance. Keep using
  the /orchestration skill as we were doing. Do the matchesCandidate change last, and make sure to get me a table of before/after performance (do
  include rg/grep's performance in the table as well) so we can be sure that we're not making the code any worse."
  - **My readings, not the user's words.**
    - **`Glob.ext` and `Glob.suffix`: PR-16's option A extends to them.** `Glob.ext`'s three guards and `Glob.suffix`'s two compare with `matches`
      (`x matches some Token.zeroOrMore`) in place of `==`, with the same behaviour. P13.46 and P13.49 make the change, each with its own gate
      (`walk_ignore_rules walk_ignore_strategies walk_ignore_suffix tree_files`); PLAN.md now cites A-28 as the user's explicit word for these two.
    - **Q-29: answered yes, PR-19 option A accepted, with the user's condition** "as long as it doesn't mess with performance". Read as P13.55's gate,
      which replaces the gate printed there for this task only: every case of `scripts/bench.sh`, with GNU grep beside rg (`-g`), five runs of each
      binary (`-n 5`), base first and then new, compared on the **mean** of the five runs with
      `/home/semar/.cache/leangrep-baselines/phase13-orca/mean_table.py` (as A-27); every case `ok`; no case more than 8% slower on the mean, after
      Phase 13 rule 7's paired batches for any case over 8% on the first pair; and **the whole before/after table, with rg's and GNU grep's columns,
      shown to the user and kept in PROGRESS.md**. If the change is slower beyond that, it is undone and P13.55 and P13.56 take PR-19's option C
      (the swap dropped, the set's theorem stays tested: suite `glob`, `setspec`).
    - **Order: "Do the matchesCandidate change last".** The open tasks run P13.46, P13.49, P13.52, P13.53, P13.54, then P13.55 (the change), then
      P13.56 (the theorem that needs it). That is their file order already; nothing in PLAN.md is reordered. These seven are the only open tasks
      of Phase 13 (P13.21, P13.28 and P13.29 are done), and P13.55 is the last port change of the phase.
    - **"Keep using the /orchestration skill as we were doing"** is a note on how the work is run (Orca workers, one per task, verified by the
      coordinator). Nothing in the repository changes for it.
    - **"Lets finish the proofs for now"** is read as: finish Phase 13's open tasks (the seven above); no new proof project is started.
    - Statuses: PR-19 "accepted, option A, A-28"; Q-29 moves to the answered line ("Q-29 as A-28"); the open questions are Q-19 only; numbering
      continues from Q-30.

- **A-29 (PR-20; session 220, a planning session that ended in a question-by-question interview).** The user asked: "I want you to explore this
  repo searching for opportunities that would increase performance, while proving theorems to say that the implementation is correct. Gather context
  and get me around 3-5 possible ways to do so. You may use ripgrep, grep, and even papers as a reference." PR-20 has what was found and the five
  candidates. Eleven questions followed, each with a recommendation; the user's words for each:
  1. Engineering that no theorem makes faster (the sink and printer path), allowed if every rewritten function ships with a "new equals old"
     theorem: "yes, the recommendation is good."
  2. A semantics for the NFA with the PikeVM proved against it (candidate 5), kept out of this round: "yes lets keep it out of this round"
  3. The search entry: variant A (remove the allocations, Rust's shape kept) as the step, variant B (a batched scan, an `Api` change) as a named
     fallback if `one_every_line` is still above 5 times rg: "sure go with your recommendation"
  4. Needle sets, the cheap route or Aho-Corasick (the recommendation was the cheap route): "lets port Aho-Corasick, make it the last step of this
     round."
  5. The two cheap needle items (a faster `verify`; no Rabin-Karp prefilter above 64 needles), still done, and early: "lets do both early as
     recommended"
  6. Seven new `scripts/bench.sh` cases before any port change, with the geometric mean reported over the 47 old cases and over all 54: "yes, lets
     add them as bench cases"
  7. The gate: Phase 13's rule 7 for each task, on all 54 cases; a gain required on a named target case or the change is undone; the full table
     (mean of five, rg and GNU grep) shown after each step and at the end: "yes sounds good"
  8. The order (bench cases; sink and printer; search entry; needle items; regex compile; Aho-Corasick): "yes the order is good"
  9. What ends the round, the six steps or a speed target: "the six steps, but we should only include the step in the final code if it produces a
     faster result"
  10. How a step that is not faster stays out: each step on its own worktree branch, merged only if faster, all or nothing, the branch kept, the
      numbers recorded on `main`: "your suggestion is good."
  11. How the plan is written (the recommendation: PR-20 and the phase now with step 1 in exact text, and an opening task per step that prototypes
      and then writes the step's tasks): "I like the now: part of the recommendation. but the "each opening task" will be different. I'll make a
      proper plan for each using fable in other sessions and only then start the implementation"
  - **My readings, not the user's words.**
    - **PR-20 is accepted as answered above**, and planned as PLAN.md Phase 18. Its rules 1 to 8 are answers 1, 3, 7, 9 and 10 written out.
    - **Answer 9 and answer 10 together** are Phase 18's rules 4 and 5: a task's port change that does not make a target case faster by more than
      the 8% noise is undone, and a step reaches `main` only as a whole and only if it is faster. So a prerequisite that gains nothing alone (a
      `partial def` made total, the Aho-Corasick port before it is used) is never on `main` without the speedup it serves. D-019 is amended for it.
    - **Answers 7 and 10 on a preparation task** (rule 4's last sentences): answer 7's "a gain is required" cannot be asked of a task that only
      prepares (totality, a port not used yet, a theorem), and answer 10 says such work rides with the speedup. So a task its step's plan names
      as preparation has the not-slower gate alone, its gain is judged at the task that uses it, and it is undone with that task.
    - **Answer 4 reverses D-013 for Aho-Corasick** (amended there). Which automata are ported, and where the port is used, is for the user's plan
      of P18.6.
    - **Answer 11**: P18.1 is written in exact text and is the only task of the phase a session may take. P18.2 to P18.6 stand in PLAN.md as
      briefs with no status marker (what was measured, the code, the theorem the rule asks for, what must keep compiling); the user plans each in
      a session of its own, and a session that finds no `[ ]` task stops. "fable" is the model the user will plan with.
    - **Not asked, and so unchanged**: the FFI policy (Phase 18 rule 9: no new C, no SIMD beyond A-26's `memchr` family), SCOPE.md, every `Api.lean`.
    - **Mine, not asked in so many words**: `scripts/mean-table.py`. The tables of A-27 and A-28 were made with `mean_table.py`, a file outside
      the repository. Answers 6 and 7 ask for that table after every step with two geometric means, so this session put the tool in the
      repository and added the second line of means (the first 47 cases). It reproduces the last line of Phase 13's final table.
    - Statuses: PR-20 "accepted, A-29; planned as PLAN.md Phase 18". No new open question; Q-19 is still the only one, and numbering continues
      from Q-30.

### Answers from the user (2026-11-25)

- **A-30 (PLAN.md P18.2; session 221, a planning session).** The user asked: "I want you to read CLAUDE.md, DECISIONS.md, PROGRESS.md and PLAN.md.
  This is a planning session only. I want you to help me plan the P18.2 task properly, so that a weaker agent can pick up the task easily to start
  the implementation." It is the session that A-29's answer 11 announced for the step. PLAN.md P18.2 now holds five tasks in exact text (P18.2a to
  P18.2e), and PROGRESS.md session 221 has what was measured to write them. Nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`,
  `scripts/` or `c/` changed; of the documents, PLAN.md, PROGRESS.md, this file and one sentence of CLAUDE.md.
  - **My readings, not the user's words.**
    - **An attribute is not a rewrite.** Phase 18's rule 1 asks a theorem of "every port definition a step rewrites or replaces". `@[inline]` and
      `@[specialize]` change the compiled code and leave the definition's term as it is, so there is nothing to state. P18.2a and P18.2c are such
      tasks: they ship no theorem, and their guard is the proof library that still compiles and the four commands. Two of the step's four port tasks
      are of this kind and they carry a large part of its gain, so the reading is also an open question (Q-30). It holds nothing back.
    - **An I/O definition can carry rule 1's theorem when the change only gives an expression a name.** P18.2b's `searchPathOn` and `searchStdinOn`
      are in `Leangrep/Core/Search.lean`, outside the pure core. Each is proved equal to the `fun` it replaces: an equation between `IO` actions, by
      `rfl`. PR-20 left I/O out because a theorem says nothing there. That still holds for a change of what the process does (when bytes reach
      stdout, at which write an error surfaces), and no such change is planned (PR-21).
    - **P18.2b's two theorems have no run-first check.** Phase 13's rule 3 and TESTING.md section 7 ask an executable check of every proved
      statement. `searchPathOn_eq` and `searchStdinOn_eq` are equations between `IO` actions that hold by unfolding a definition (`rfl`): running
      both sides would compare two runs of the same search. The task says so and adds none. P18.2d's theorems have theirs
      (`isSuffixRangeChecks` in suite `printer-util`).
    - **The step's records stay on its branch until its closing task.** P18.2a to P18.2d commit to the branch `p18.2` in the worktree
      `../leangrep-p18.2`: the port change, the `[x]`, the PROGRESS.md entry. On `main` their markers stay `[ ]` until P18.2e, so a session that
      looks for the step's next task reads PLAN.md in the worktree. This is rule 5 ("a step is a branch") written out; D-019's amendment covers it.
      CLAUDE.md's Git fact has one more sentence for it, and the tasks tell an implementer to run every command as `cd ../leangrep-p18.2 && ...`:
      a shell that starts each call in the main checkout would otherwise test `main`, unchanged, and pass.
    - **The base binary of rules 3 and 6 is kept in `.lake/p18.2/` of the worktree** (not tracked, and not a session's scratchpad), with the
      outputs of each task's gate: the step runs over several sessions.
    - **The closing task (P18.2e) merges by rule 5 without asking again**: it shows the user the table in its last message and merges when a target
      case is more than 8% faster and no case more than 8% slower. A-29's answer 10 gives the rule and does not say who merges; if the user wants to
      decide the merge, P18.2e's step 4a is the place to say so before it runs.
    - **P18.1 was still `[ ]` when the step was planned.** The measurements used P18.1's two insertions in `scripts/bench.sh`, uncommitted, in a
      scratch worktree. The tasks depend on P18.1.
    - Statuses: PR-21 "proposed". Open questions: Q-19, Q-30 and Q-31; numbering continues from Q-32.
- **A-31 (PLAN.md P18.3; session 222, a planning session).** The user asked: "I want you to read CLAUDE.md, DECISIONS.md, PROGRESS.md and PLAN.md.
  This is a planning session only. I want you to help me plan the P18.3 task properly, so that a weaker agent can pick up the task easily to start
  the implementation." It is the session that A-29's answer 11 announced for the step. PLAN.md P18.3 now holds three tasks in exact text (P18.3a to
  P18.3c; P18.3b waits for the user's answer to Q-33), and PROGRESS.md session 222 has what was measured to write them. Nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`,
  `scripts/` or `c/` changed; of the documents, PLAN.md, PROGRESS.md, this file and one reference in CLAUDE.md.
  - **My readings, not the user's words.**
    - **The step is built after P18.2e, not beside P18.2.** Phase 18 said the two steps "may run side by side" because session 220 expected them
      in different trees. As planned, P18.3b changes `Leangrep/Searcher/Core.lean`, where P18.2a adds attributes, and every number of P18.3 was
      measured on the tree with P18.2 (the tree after P18.2d, binary `73354a300d935678`). So P18.3a depends on P18.2e and the branch `p18.3` is cut
      from the `main` P18.2e leaves. If P18.2 ends "not merged", the text still applies (P18.2 changes no line P18.3 names: the step's patch passes
      `git apply --check` on `72f1791`); its expected times do not, and the gate decides.
    - **The step's two port tasks are not the ones the brief expected.** The brief named the allocations of one entry into the lazy DFA and, as a
      prerequisite, `fwdLoop` and `fwdAfter` made total. Measured: (1) two of the brief's four target cases, `-c e` and `--count-matches e`, are one
      literal and never enter the lazy DFA (`meta`'s `Pre` answers them); (2) inlining the lazy DFA's helpers and the accessors they read is what moves
      the two cases that do enter it (P18.3a); (3) the other gain is one level up, in the searcher: the `for` loop of `matchByLineFast`, one round for
      each matching line (P18.3b); (4) every other variant built moved no case beyond the noise (PLAN.md P18.3, finding 5). The prerequisite is
      therefore not built: no task rewrites inside the loop or states a theorem about it. `matchByLineFast` is not in the brief's list of functions;
      it is the caller of `findByLineFast`, the loop that makes the entry once for each line, and I read it as part of "the search entry".
    - **An attribute-only task again** (P18.3a, 37 lines): the reading of A-30, which Q-30 still asks the user to confirm. It holds nothing back.
    - **The old loop stays as the specification.** P18.3b leaves `matchByLineFast` as it is (minus the word `private`, so that a theorem can name it),
      adds `matchByLineFastGo`, proves `matchByLineFastGo buf (buf.size + 1) = matchByLineFast buf`, and switches the one call. That is P13.32's shape
      (`scanFwd` and `scanFwdFast`). The theorem is for every lawful monad under the searcher's monad, every matcher and every sink: more than rule 1's
      "a concrete instance", because the loop's own structure needs no law of `Sink` or `Matcher`.
    - **`IO` is proved lawful in the proof library.** This toolchain's core has no `LawfulMonad` instance for `IO` (`IO` is `EIO IO.Error`, `EIO ε` is
      `EST ε IO.RealWorld`, a function of the state). Without one the theorem would cover the test suites' `Id` and not the monad the binary runs in. So
      `LeangrepProofs/Searcher/Core.lean` proves `LawfulMonad (EST ε σ)` (each law by cases on the first action's result) and derives the instance for
      `EIO ε`; `matchByLineFastGo_eq_io` is the theorem at `IO`. The instances are in `LeangrepProofs`, which nothing imports: the port does not see them.
    - **P18.3b's theorem has a run-first check** (`matchByLineFastGoChecks`, suite `searcher-glue`: both loops in `Id` on the same core, 1,440
      comparisons), as Phase 13's rule 3 asks of a statement that is not `rfl`. The two instances have none: they are about core's `EST`, not the port.
    - **A task measured at rule 4's bar is written and held back, not planned to be dropped.** P18.3b's two target cases are 6.8% and 8.0%
      faster (`one_every_line` 411 to 383 ms, `one_count_dense` 75 to 69; the best of five passes of five runs), a third 4.8%, no case slower by
      rule 3. Rule 4 asks "more than 8%" of one best of five, the noise of such a cell, so its gate would pass or fail by chance. I did not
      bundle it with P18.3a to carry it over the bar, and I did not lower the bar: whether a proved rewrite with a gain of that size is built is the
      user's rule to set (Q-33). The task holds the full text (definitions, check, proof), is not taken without the answer, and P18.3c runs without it.
    - **Rule 7's number is known before the step is built**: `one_every_line` is 13.7 times rg after P18.3a and 12.8 after P18.3b (PLAN.md P18.3 has the table), not 5.
      So P18.3c, the closing task, writes variant B as a proposal whatever the merge decides, and does not build it. This session's profile also says
      what variant B can reach: the candidate search is 38.3% of the case after P18.3a, the searcher's own round 28.0%, the sink's half 24.3%, so a
      batched scan alone leaves it near 8 times rg. That is in P18.3c's text for the proposal, in PR-22 and in Q-32.
    - **The closing task merges by rule 5 without asking again**, as P18.2e does (A-30).
    - **P18.1 and P18.2 were still `[ ]` when the step was planned.** The measurements used a scratch worktree with P18.1's two insertions and
      P18.2's four port tasks applied from session 221's patch (the binary it built is the one PLAN.md P18.2d prints).
    - **The sha256 a task prints is that of its text as printed.** The binaries timed were built without the two module-header bullets
      (`31219050b9b31932`, `f0d3409ccb49eeb9`); the nine lines of comment P18.3a adds to `Hybrid/Search.lean` move the line numbers inside two
      `panic!` messages, so the text as printed builds `43538b2d89d10579` and `14b7439b47272c64` (the generated C differs in those two numbers
      only; both pairs timed the same on the target cases). The tasks print both.
    - Statuses: PR-22 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32 and Q-33; numbering continues from Q-34.
- **A-32 (PLAN.md P18.4; session 223, a planning session).** The user asked: "I want you to read CLAUDE.md, DECISIONS.md, PROGRESS.md and PLAN.md.
  This is a planning session only. I want you to help me plan the P18.4 task properly, so that a weaker agent can pick up the task easily to start
  the implementation." It is the session that A-29's answer 11 announced for the step. PLAN.md P18.4 now holds two tasks in exact text (P18.4a and
  P18.4b), and PROGRESS.md session 223 has what was measured to write them. Nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`,
  `scripts/` or `c/` changed; of the documents, PLAN.md, PROGRESS.md, this file and one reference in CLAUDE.md.
  - **My readings, not the user's words.**
    - **Of the brief's two items, one is planned.** A-29's answer 5 was "lets do both early as recommended": a faster `verify`, and no Rabin-Karp
      prefilter above 64 needles. The first is P18.4a. The second was built and measured, and is not a task: it makes its target case 2.7 times
      faster (156 to 58 ms) and it costs three things the brief did not know (session 220 prototyped nothing): (1) a set that loses its prefilter
      stops being `meta`'s `Pre` and builds an NFA and a lazy DFA, 1.2 to 3.2 ms of start-up, so `compile_words_100` goes from 8 to 10 ms, past
      rule 3's 8% at a task's gate and rule 5's at the step's merge; (2) that NFA is built under `--regex-size-limit`, so the difference from rg
      that D-026 closed in session 145 is back for exact sets of 65 to 250 literals; (3) a word list under `-w` is four times slower
      (198 to 775 ms), a shape no bench case has. A rule of the phase, a decision of part 2 and the trade of one pattern shape
      against another are the user's to set, so I did not write a task that needs all three waived, and I did not decide the item away either:
      Q-34 asks, PR-23 has the item with its variants, and a draft of its task (port change, suite, proofs, all run) is kept with the
      evidence. The draft is not a task to take: it would need a short planning session first (PR-23 item 1 says why).
    - **That item is an interim for P18.6 in any form.** rg has the same bound of 64 needles: its Teddy refuses more
      (`packed/teddy/builder.rs:113`) and `Choice::new` then builds Aho-Corasick. The port's skip scan stands where Teddy stands and the rolling
      scan above 64 where Aho-Corasick will. P18.6's plan has its numbers from this session: the lazy DFA alone searches 101 words in 57 ms (rg
      31; the rolling scan 157) and costs about 2 ms of start-up for them, which an Aho-Corasick `Pre` would not.
    - **The step is built after P18.3c**, in file order (A-29, answer 8). It shares no file with P18.2 or P18.3 (P18.4a was applied to
      `11af777`, a tree without them, and builds there), so nothing forces the order; but every number was measured on the tree with P18.2 and
      P18.3a (binary `43538b2d89d10579`), and one step at a time keeps one worktree's records. Phase 18's "P18.4 and P18.5 may run side by
      side" stands, for P18.5's plan to use or not.
    - **`verify` is rewritten in place, and its old body stays inside it.** P18.4a's `verify` runs the new loop (`verifyGo`: machine-word
      indices, unchecked reads) when the range lies inside the haystack, and otherwise is the expression it was before. So rule 1's theorem,
      `verify_eq`, says the function equals its former body on every input, with no hypothesis, and `verify_iff` (P13.2's statement, the one
      every other theorem reads `verify` through; the brief said P13.3) is unchanged and proved from it. The price is one test that cannot fail
      at run time (`hay.usize.toNat = hay.size`), the device of `findAtSkip` (P13.6). A new name beside the old function, as P13.32 and P18.3b
      have, would have put a rewrite into every proof that mentions `rk.verify`; only `verify_iff` unfolds it.
    - **P18.4a's check does not run a `stop` past the haystack.** There the old comparison reads `hay[i]!` out of bounds when the needle
      crosses the end, a panic, which the test driver counts as a failure; the new `verify` runs that same comparison there. No caller passes
      such a `stop` (`matchAt`, `findAt` and `findAtSkip` clamp it; `prefixIds` and `suffixIds` pass the size). `verify_eq` is what covers
      those inputs.
    - **P18.4a also adds 26 differential cases**, for sets of 70, 71 and 130 needles. They were written for the second item; they stay
      because `needles.sh` had no set above 64 needles, and such a set is searched by the rolling scan, which calls the function P18.4a
      rewrites.
    - **The way that keeps `Pre` was measured and is not planned**: the skip scan with no bound on the needles is 17% faster on 101 words and
      twice as slow on 100 words of 9 bytes or more (PLAN.md P18.4, finding 6).
    - **The form of `verify` was chosen for where it leaves another function.** Two forms of the same change were built. The first made two
      controls 5 to 10% slower while running fewer instructions: it makes `verify` 336 bytes longer where the second makes it 288, and that moves
      `findSkipFrom`, which holds the skip scan's loop, to an address that is 32 modulo 64, where it costs 10% more cycles than at 16 or 48
      (PLAN.md P18.4, finding 7: `perf stat` on ten builds). P18.4a prints the second form, which lands on 48 on the bases the plan expects. This is a property of one
      binary on one CPU (a Ryzen 9 5950X), not of the code, and it says something about the phase's gate: rule 3 reads such a move as a slower
      case. I did not change the rule. P18.4a's gate says how to recognise the effect (two addresses, two instruction counts) and tells a
      session that meets it on another base to stop and report, neither to undo the task nor to mark it done; Q-35 asks the user.
    - **The closing task merges by rule 5 without asking again**, as P18.2e and P18.3c do (A-30), with one difference that is my reading of
      rules 5 and 6: P18.4b settles any case that the table's line "more than 8% slower on the mean" names by three paired batches before
      it decides, where P18.2e and P18.3c send only a case under 13 ms there. The reason is what this session saw on a machine in use: three
      runs of that table named three, five and five cases, never the same ones, the last five (40 to 70 ms each) all level in three passes
      of best of five. Q-35 asks the user about it with the rest.
    - **P18.1 to P18.3c were still `[ ]` when the step was planned.** The measurements used a scratch worktree with P18.1's two insertions,
      P18.2's four port tasks (session 221's patch) and P18.3a applied from PLAN.md's text by session 222's script; the binary it built is the
      one PLAN.md P18.3a prints. P18.3b, which waits for Q-33, was not applied.
    - Statuses: PR-23 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32, Q-33, Q-34 and Q-35; numbering continues from Q-36.

- **A-33 (Phase 18 plan review, session 224).** The user requested the review fixes in the
  plan and companion documents. Keep the strict 8% thresholds. PLAN.md specifies a fixed
  A/B/B/A schedule and pooled means for task and merge decisions. This settles Q-35 for the
  current plan. Profile counters and alignment explain measured changes. A runtime regression
  on the shipped binary counts against its gate. Q-33 still concerns permission to build
  P18.3b. A late candidate starts from the retained main tip. PR-24 records further candidates.

- **A-34 (Phase 18 timing floor).** Apply the strict 8% gain and regression checks at task
  and merge gates only to cases with an unrounded pooled leangrep baseline mean of at least
  30 ms. Shorter cases retain their timings and output checks. A 10 → 11 ms change is informational.

- **A-35 (Q-33, Q-36, Q-37; after the orchestrated run of P18.1 to P18.4b, sessions 225 to 234).** The coordinator reported the run and the
  three open questions; the user answered:
  - Q-33: "we should use the rule that really small values <20ms do not necessarily follow the 8% rule since small deviations even in CPU usage
    may stray them", and, asked whether to keep A-34's 30 ms floor or set 20 ms: "about Q-33, we can keep the 30ms".
  - Q-36: "sure we can change Matcher's api if it makes the program faster and doesn't introduce any errors".
  - Q-37, after the coordinator's explanation (options A keep the rule, B one confirmation schedule, C robust statistics, D less noise at
    the source; the recommendation B with the RAM-disk part of D, then re-time P18.4a's preserved candidate): "sure we can use the
    recommendation of B plus RAM disk part of D. Lets also start using the median value and increase the number of runs from 5 to 9 in order
    to try and diminish the non-deterministic result that happens on the performance on this case."
  - **My readings, not the user's words.**
    - **Q-33 is answered yes**: P18.3b is built, by its late path (PLAN.md P18.3b, "If approval arrives after P18.3c"), and judged by the
      gate of this answer with A-34's floor of 30 ms unchanged. The user did not say "build" in so many words; the answer sets the rule
      P18.3b is to be judged by, which I read as the approval Q-33 asked for.
    - **Q-36 is answered yes**: PR-25 (variant B) is accepted in principle: `Matcher`'s `Api` may change, under Phase 18 rule 1 (a proof that
      the new search equals the old, which is "doesn't introduce any errors") and rules 3 and 4 (the gate, which is "faster"). It is not
      planned: A-29 answer 11 still asks a planning session of its own before any implementation, and none of this run's tasks builds it.
    - **Q-37 is answered by a new timing protocol** for every task gate and merge gate of Phase 18 from now on (PLAN.md "Paired timing and
      safe task rollback" as amended):
      1. **Nine runs per batch.** Each batch is `-n 9` (both suites), so a schedule A, B, B, A gives 18 samples per binary per case.
      2. **Medians decide.** Rules 3 and 4 and A-34's floor read the median of the pooled samples of each binary (integer nanoseconds,
         twice the median for an even count), not the mean: a case is eligible iff A's median is at least 30 ms; it regresses iff B's median
         exceeds 1.08 times A's; a target gains iff B's median is below 0.92 times A's. The table of rule 6 keeps its means and its two lines
         of geometric means, so that it compares with every earlier table; the decision is the median reading printed below it.
      3. **The run directory on a RAM disk.** Every run's output, rg's reference output and the RSS files go to a tmpfs directory, not to the
         disk (`json_*` and `*invert*` cases write tens of megabytes a run). Profiles stay on the disk.
      4. **One confirmation schedule.** If a schedule's only eligible regressions are cases that are not the task's (or the merge's) targets,
         exactly one more complete schedule (A, B, B, A, both suites) is run, decided before it is run. A case then counts as a regression
         only if it regresses in the confirmation schedule **and** in the two schedules pooled (36 samples per binary). Rule 4's gain must
         hold in the first schedule and, when a confirmation runs, in the two pooled. A target that regresses, or a target with no gain,
         fails the gate with no confirmation.
      5. **No discretionary discards.** The confirmation schedule replaces the judgement-based repeats of this run (P18.2c one, P18.3a two,
         P18.4a one, each discarded on evidence that rg itself or the same binary's other batch was disturbed). A schedule is invalid, and
         is repeated whole with the failed evidence kept, only for a mechanical reason: a row that is not `ok`, an exit status that is not
         0, an interrupted invocation, `GATE INVALID`, or a 1-minute load of 2 or more at the start of a batch.
    - **The protocol is checked before it is used.** A replay of this run's logs under medians shows that medians alone would not have
      passed P18.4a (its deciding schedule reads `one_invert` +14.9% and `json_invert_8m` +10.8% on medians; the candidate against itself
      across its two schedules +15.8% on `one_invert`), so the confirmation schedule and the RAM disk carry the fix. PLAN.md P18.1b, the
      harness task of this answer, ends with a null test: main's binary against itself in one complete schedule must show no eligible
      regression and no eligible gain. If it shows one, the user is told before any task is judged by the new protocol.
    - **P18.4a is re-timed** (the recommendation the user accepted), as PLAN.md P18.4c: its preserved candidate (`69f7908` on branch
      `p18.4`, binary `022f51a8cc1fd16a`) against `main`'s binary, which is still its base `43538b2d89d10579`, under the new protocol. Its
      records as "not merged" (sessions 233 and 234) stay as the history of the old protocol.
    - **Order**: P18.1b, then P18.4c, then P18.3b's late path and its repeat of P18.3c, each against the `main` the one before leaves
      (with P18.4a merged, P18.3b on top builds `4768ba426950602a`, PLAN.md P18.4's worktree paragraph).
    - Statuses: Q-33, Q-36 and Q-37 answered here. PR-25 "accepted in principle (A-35), not planned". Open questions: Q-19, Q-30, Q-31,
      Q-32 and Q-34; numbering continues from Q-38.

### Answers from the user (2026-11-26)

- **A-36 (PLAN.md P18.5; session 237, a planning session).** The user asked: "I want you to read CLAUDE.md, DECISIONS.md, PROGRESS.md and PLAN.md.
  This is a planning session only. I want you to help me plan the P18.5 task properly, so that a weaker agent can pick up the task easily to start
  the implementation." It is the session that A-29's answer 11 announced for the step. PLAN.md P18.5 now holds three tasks in exact text (P18.5a to
  P18.5c), and PROGRESS.md session 237 has what was measured to write them. Nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`,
  `scripts/` or `c/` changed; of the documents, PLAN.md, PROGRESS.md, this file and one reference in CLAUDE.md.
  - **My readings, not the user's words.**
    - **Both items of the brief are tasks, and nothing else is.** The UTF-8 sequences of a range in one loop are P18.5a; `ByteSet` in four machine
      words is P18.5b. Each was built and timed against the binary before it (medians of 18 samples from one schedule of six batches, each started with a 1-minute load under 2 on a machine that other work was using): P18.5a takes `start_unicode` from
      62.2 to 56.2 ms, P18.5b takes it on to 41.2 (rg: 12.2) and `compile_words_10k` from 112.4 to 87.0.
      The four things the brief left "for the plan to weigh" were weighed, with others the profiles showed, and none is a task: PLAN.md P18.5
      ("What the step leaves out") and PR-26 have each with its number and its reason.
    - **The tasks stand in the other order than the brief names them, because of where the `ByteSet` change leaves other code.** The first
      schedule of the session had `ByteSet` first. That binary alone read `ml_dense_1m` 8.85% slower than `main` (an eligible regression in the
      pooled reading and in both pairs), a multi-line search that never touches a `ByteSet`; with the sequences on top it read +1.15%. The
      counters say it is the place of the code, not the code: 1.4 million fewer instructions and 5% more cycles, in both binaries that have the
      change (PLAN.md P18.5, finding 8). With the sequences first, the schedule was run again: the two task gates read that case at +2.3%
      and +2.7%, and no comparison has an eligible regression. I did not change the code for where it lands (A-32 did, and A-33's answer was
      that a regression of the shipped binary counts); the order changes which two binaries a task gate compares, not the binary the step
      ships: the merge still compares `main` with both tasks, +5.1% on that case in this schedule, which is inside rule 3 and closer to it
      than I would like. PLAN.md says what a session does when a schedule reads such a case over 8% (the one confirmation schedule, and the
      two counters).
    - **The order that passes rule 3 is near rule 4, and I did not make one task of the two to get past both.** The sequences save 6 to 9 ms
      of `start_unicode` on any base: 18.5% after `ByteSet`, 9.7% on `main` (pooled; 9.9% and 6.9% in the two pairs), where the bar is 8% and
      a task under it is dropped with no second schedule. One gate for both rewrites would be far from both lines (34% and 38% in the two
      schedules, no eligible regression). That is A-31's situation again (a proved rewrite at the bar, which I did not bundle then), and
      A-33 kept the thresholds strict, so the plan keeps a gate for each task and Q-39 asks; PLAN.md P18.5 ("One gate or two") already has
      the words for the other answer, so no session has to plan again.
    - **P18.5b is a change of representation, and rule 1 says how to prove one**: decode to the old representation and prove equality there.
      `ByteSet.toNat` is the 256-bit number the set was. The theorems are about the five operations whose bodies changed (`add`, `contains`,
      `remove`, `isEmpty`, `fromBytes`), each stated as its old body on that number, and about the type (`toNat_lt`, `toNat_inj`, `ofNat_toNat`,
      `beq_eq`: a set is its number, so the derived `==`, which now compares four words, compares what it compared). `writeTo` keeps its text with
      `toNat` where it read the field, and `containsRange`, `iter`, `iterRanges` and `ByteClassSet` are written with the operations: no theorem
      for those. The derived `Repr` prints four fields where it printed one; no test and no output reads it.
    - **`remove` no longer tests membership.** The old one subtracted the bit's power of two when the bit was set; the new one clears the bit.
      `toNat_remove` states the old body, so it is the same set in every case; the code is not the same shape.
    - **`toNat` and `ofNat` are in the port**, not only in the proof library: `writeTo` and `fromBytes` are written with them (sixteen bytes at a
      time, as before). They are the only place a big number is left, and a search does not reach it.
    - **Four `UInt64`, not two `u128`.** Lean has no 128-bit word. The brief's "moves toward Rust" is the fixed width; the header says where
      Rust's two buckets are.
    - **`toArrayFast` stands beside `toArray`, it does not replace it.** P13.42 to P13.44 are theorems about `toArray` and `next`; rewriting those
      in place would have put this task into every one of their proofs. So the old iterator stays as the port of Rust's and as the
      specification, `toArrayFast_eq` says the new loop returns the same array for every iterator with no hypothesis, and the three callers
      (two class compilers, grep-regex's `removeMatchingBytes`) change by one word each. Those callers have no theorem of their own and get
      none: the equality is what lets the word change.
    - **`lengthBoundary`, `contSplit` and `encodeRange` are parts of that one loop, not tasks.** The loop was also built with
      `splitContinuation` called as it is; writing its three rounds out is 5% more on `start_unicode` (85 samples of 755 against 49 of 685 in
      `toArrayFast.go`), and each piece has its lemma (`find_lengthBoundary`, `contSplit_eq`, `encodeRange_eq`).
    - **`encodeRange` keeps the old expression for ends it does not encode itself** (not two scalar values of one encoded length of 2 to 4
      bytes), which `next` never yields: the device of `verify` in P18.4a, and the reason `encodeRange_eq` and `toArrayFast_eq` need no
      hypothesis. Its run-first check cannot run those ends: the old expression panics there ("invalid encoded length").
    - **Five lemmas are proved twice.** The termination proof of `toArrayFast.go` needs them in the port, where CLAUDE.md lets a module keep
      `private` lemmas for its own termination; `LeangrepProofs` cannot see private names, so P18.5a's proof section proves them again under
      the same names, as P13.42 did with the mask facts.
    - **Inside a task the order is port, check, proofs.** P18.4a ran its check before any change to the port. P18.5a's check reads
      `toArrayFast` and P18.5b's reads `toNat`, which exist only after the change; Phase 13 rule 3 ("run before proving") is kept as written.
    - **The step is cut from the committed `main`, whatever it holds of P18.4c and P18.3b.** Phase 18 already said P18.4 and P18.5 may run side
      by side. Checked here: every block of the two tasks is found exactly once in the files of `69f7908` (P18.4a's candidate) as in those of
      `a8f10be`; of P18.3b's files the step touches only `LeangrepProofs.lean`, one `import` line each at different places. The counts and
      hashes the tasks print are those on `a8f10be`, and each task says what it adds.
    - **What happens when a task of a step with two port tasks is dropped is now written out** (PLAN.md P18.5, "If a task's gate fails"): the
      candidate is committed where it was built, the step continues in a new worktree at the commit before the task, on a branch `p18.5-r1`,
      with the step's `.lake/p18.5/` copied, and that path and branch are the step's from then on. Phase 18's "safe task rollback" says this in
      general; P18.4 had one port task, and the run of sessions 233 and 234 made `p18.4-r1` by hand.
    - **The plan's timing is one schedule of six batches, not a gate's four**: base, a, a+b, a+b, a, base, so that the three comparisons (the
      two task gates and the step's table) come from one run. Each batch started with a 1-minute load under 2 (1.80 to 1.93 at the six starts; the script waited for it, seven minutes before the first batch), but the machine was not quiet: another project's Lean builds and tests ran on it during the session, the 5-minute load was 2.2 to 3.5 at the starts, and the `--controls` invocation of a batch, which follows its 54 cases directly, started at 1.6 to 3.1. It is an estimate for the plan; each task runs its own gate.
    - **The closing task merges by rule 5 without asking again**, as P18.2e, P18.3c and P18.4c do (A-30), and it says what to do when `main`
      has moved while the step was built (merge `main` into the branch first, then compare that pair: "Paired timing").
    - **P18.4c and P18.3b were still `[ ]` when the step was planned**; `main` was `a8f10be`, binary `43538b2d89d10579`.
    - Statuses: PR-26 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38 and Q-39; numbering continues from Q-40.
- **A-37 (PLAN.md P18.6; session 242, a planning session).** The user asked: "I want you to read CLAUDE.md, DECISIONS.md, PROGRESS.md and PLAN.md.
  This is a planning session only. I want you to help me plan the P18.6 task properly, so that a weaker agent can pick up the task easily to start
  the implementation." It is the session that A-29's answer 11 announced for the step, the last of the phase. PLAN.md P18.6 now holds ten tasks
  (P18.6a to P18.6j): the port, the switches and their tests in exact text, the proofs as fixed statements with the route to each, and PROGRESS.md
  session 242 has what was built and measured to write them. Nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/`, `scripts/` or
  `c/` changed; of the documents, PLAN.md, PROGRESS.md, this file and one reference in CLAUDE.md.
  - **My readings, not the user's words.**
    - **Which automata, and where** (A-29 left both to this plan). Ported: the noncontiguous NFA, from which the crate builds every automaton,
      and the DFA. Not ported: the contiguous NFA. Used in the two places rg uses Aho-Corasick: `Choice.new` above 64 needles (rg's Teddy
      refuses them; the port's skip scan does too) and `Pre::from_alternation_literals` from 3,000 literals. Up to 500 needles the search is
      the DFA's, as in rg; above them it is the noncontiguous NFA's where rg's is the contiguous NFA's. I measured before choosing: the two
      automata gain on all four targets by a wide margin (PLAN.md P18.6, "The step's table"), and a DFA for the 10,000 words, which no
      automaton can beat on the search, bounds what a contiguous NFA could still save at about 70 ms of one case (finding 3). So the third
      automaton is a proposal (PR-27 item 1) and a question (Q-40), not a task; it can be added later without touching a theorem.
    - **Unanchored automata only.** rg asks for `StartKind::Both`. No search of ripgrep asks a `Pre` for an anchored match, so the port
      builds unanchored automata and answers `Choice.prefix` with the packed Rabin-Karp's `matchAt`, which is proved (P13.4) and whose
      searcher the new constructor keeps. Also in Q-40.
    - **Leftmost-first only, and only what regex-automata calls.** The other match kinds, the overlapping and stream searches, the crate's
      own prefilters and `ascii_case_insensitive` are not ported: regex-automata uses none of them. globset's prefix and suffix strategies stay
      on `prefixIds` and `suffixIds` (P12.10b).
    - **`one_words_1k` is not a target**, though the brief lists it: its 1,009 literals are neither exact prefixes (more than 250) nor 3,000,
      in rg as in the port, so neither entry reaches it.
    - **Four differences from Rust's structure, each for the proofs** (CLAUDE.md rule 5; the module headers have them). A state's transitions
      and matches are arrays, where Rust threads linked lists through two shared vectors: a list inside an array has no structural recursion.
      The breadth-first fill of the failure transitions takes the queue a level at a time with a bound on the levels: the queue with a head
      index, which I built first, needs a counting argument to show its bound is never reached. `Compiler::compile` is three definitions
      (`NFA.trie`, `NFA.unshuffled`, `NFA.new`), so that a theorem and a test can name the automaton between the phases. IDs are `Nat`, so no
      build can fail with an overflow, and `Remapper` inverts its permutation in one pass where Rust follows each cycle with a `loop`.
    - **Rule 1 has three obligations in this step, and the third has no "new equals old".** The automaton's search is proved leftmost-first
      (`find_spec`). The prefilter above 64 needles is proved equal to the rolling scan it replaces (`find_eq_findAt`,
      `Choice.find_ahoCorasick_eq_rabinKarp`). The strategy from 3,000 literals replaces `Core`, and that the regex engine's match of an
      alternation of literals is the leftmost-first literal needs the NFA semantics that A-29 answer 2 left out of the round; PR-20 candidate 3,
      accepted with the round, says that link "stays tested". The plan proves what the new strategy returns and tests the link (a suite check of
      the `Pre` against `Core`, 33 differential cases). Q-41 asks whether that is the rule as the user means it.
    - **The theorems assume a needle and no empty needle** (`0 < pats.size`, `∀ i, 0 < pats[i]!.size`), which both entries guarantee before
      they build (`Choice.new`'s guard; `RabinKarp.new` inside `ahoCorasickNew`). The port handles an empty needle as Rust does, and the crate's
      tests with empty needles pass; the theorem does not cover it.
    - **The proof is split at a specification of the automaton, and this session proved the upper half.** `Sem` says what the search needs of
      an automaton; `tryFindFwd_spec` (the search of any automaton with `Sem` is `IsLeftmostFirst`) compiled here and is P18.6b as printed.
      `Sem` for the two automata is five tasks (P18.6c to P18.6g), whose statements are fixed, typechecked and run (1,013,436 checks), and on
      top of which the assembled theorems compile; their proofs are not written. That is Phase 13's way of planning a proof (statements, a
      run-first check, the route), not P18.5's (the whole proof printed): the builder's proofs are several sessions of work.
    - **The switches come after the proofs**, so the gates come last. `Choice.find_exact` gains a case with the new constructor, and Phase 13
      rule 6 does not let it wait for its proof. The order is P13.6 to P13.8's, which the brief named. What stands against a failed gate after
      the proof work is this session's schedule on the text of both switches.
    - **A task that changes no binary has no schedule.** P18.6a to P18.6g add modules that `Leangrep.lean` does not import until P18.6h, and
      proofs. Checked: with them the binary's sha256 is `main`'s. Rule 3 compares a candidate with the binary before it and rule 4 asks no gain
      of preparation, so the gate of those seven tasks is that equality.
    - **A stage structure may gain a field; a printed theorem may not change.** `TransWF`, `TrieWF` and `FailWF` are the proof tasks' tools:
      if a proof needs one more fact of the automaton, it is added where the structure is established. Phase 13 rule 1 holds for the theorems
      the "done when" lines name and for the definitions their statements mention.
    - **The step is not merged with an unfinished proof**, whatever its table says (P18.6j, step 3): rule 1. Otherwise the closing task
      merges by rule 5 without asking again, as P18.2e to P18.5c do (A-30).
    - **If P18.6h's gate fails, the session stops and reports**, because P18.6i's text needs P18.6h's constructor; I did not write a second
      form of P18.6i for a case the measurements make unlikely.
    - **D-026 closes with P18.6i**, and D-013's amendments are written by P18.6h and P18.6i when their gates hold, not by this session.
    - **The plan's timing is one schedule of six batches** (base, P18.6h, both, both, P18.6h, base), on a machine that other work was using:
      each batch started with a 1-minute load under 2 (1.40 to 1.99 at the six starts), with the 5-minute load at 2.3 to 2.8 at the first three. It is an estimate for the plan; each switch runs its own gate.
    - Statuses: PR-27 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38, Q-39, Q-40 and Q-41; numbering continues from Q-42.
- **A-38 (PLAN.md P18.6 as revised; Q-41; session 243, before the orchestrated run of P18.6).** After a review of session 242's plan the user
  revised P18.6 in PLAN.md (an edit of the main checkout's working copy: 197 lines added and 929 removed against `be8bacc`) and gave it to the
  coordinator of the run: "Use the revised P18.6 plan with h-prep, independent h and i gates, and j's fresh integration worktree. Session 242's
  prototype results are historical evidence. P18.5c is the prerequisite. P18.3b may remain open." The coordinator found the revision
  uncommitted and asked how to commit it and how the run should treat Q-41. The user chose "PLAN.md + records" (PLAN.md as the user left it,
  this entry and PROGRESS.md session 243, one commit on `main`) and, for Q-41, "Accept the tested link".
  - **Q-41, answered: yes.** Q-41 asked whether rule 1 of Phase 18 is met for P18.6i, which replaces `Core` by Aho-Corasick for a plain
    alternation of 3,000 literals or more, when the link "the regex engine's match of an alternation of literals is the leftmost-first
    occurrence of a literal" is tested and not proved (it needs the semantics of the NFA that A-29 answer 2 left out of the round). The user
    accepts the tested link. P18.6i runs, and is retained if its proofs (the extraction theorem of its step 4, composed with P18.6h-prep's
    contracts), its directed checks, the 33 differential cases and its gate pass. PLAN.md's words "empirical under Q-41" and "if that reading
    is declined" are read with this answer: it is not declined. Q-40 stays open; nothing waits on it.
  - **What the revision changes** (PLAN.md has the text; `git diff be8bacc..HEAD -- PLAN.md` at this entry's commit has every line).
    - *A task is added between P18.6g and the switches: P18.6h-prep.* It adds the constructor `Choice.ahoCorasick ac rk` and one internal
      builder, `Choice.fromRabinKarp rk`, with two named budgets (total needle bytes; entries of the DFA's table; 1 MiB and 4,000,000 to start
      the calibration the task records): above the first it returns the rolling choice, for at most 500 needles within the second the DFA,
      otherwise the noncontiguous NFA, which is built once. It proves that, for `RabinKarp.new needles = some rk`, every backend the builder
      returns searches as `rk.findAt` on every clipped range and answers prefixes with `rk.matchAt`. `Leangrep.lean` imports the five modules
      in this task, and both production dispatches stay as they are. If linking changes the binary, the task is compared with P18.6g under
      rule 3; rule 4 waives only the gain.
    - *P18.6h is the first switch alone*: the last branch of `Choice.new` (a Rabin-Karp searcher with no skip table) calls the builder;
      `Choice.find_ahoCorasick_eq_rabinKarp` is proved from P18.6h-prep's theorem; the gate is against the binary of P18.6h-prep, with the
      targets `one_words_100` and `ctl_words_100_w`, and `compile_words_100`, the start-up delta and the peak RSS are reported though under
      the floor. Session 242's exact text of P18.6h (`ahoCorasickNew`, the fifteen proof edits) is no longer in PLAN.md: it is in
      `be8bacc`'s PLAN.md and in the planning cache, as history.
    - *P18.6i depends on P18.6h-prep, not on P18.6h.* It starts from the commit retained after P18.6h's decision, also when P18.6h was
      dropped. `Pre.fromAlternationLiterals` builds the Rabin-Karp searcher and calls `Choice.fromRabinKarp`. A proof module under
      `LeangrepProofs/RegexAutomata/Meta/` proves, before the dispatch edit, that a successful extraction keeps each alternative's bytes, the
      order and the duplicates (step 4); step 5 adds directed checks of the `Pre` against `Core`.
    - *A failed gate* ("Record and resume after a gate" replaces "If a timed task's gate fails"): the candidate, its binary and its evidence
      stay on its branch, and the step goes on in a fresh worktree at the recorded pre-switch commit, on a fresh branch. P18.6i is attempted
      even if P18.6h failed. Only retained switches give target rows to the final gate.
    - *P18.6j*: a fresh integration worktree at the full ID of the current `main` commit; the retained commit merged there with
      `git merge --no-ff`; the four commands and the final schedule on that pair; the records committed there; `main` updated by the
      coordinator alone, with `git merge --ff-only` of the verified full ID. On no merge only the decision records go to `main`, with
      `[dropped]` for a dropped task.
    - *The hypothesis `hne`* (no needle is empty) is threaded through `nextState_spec_of`, `nextState_spec` and `sem_of_failWF` (P18.6d,
      P18.6f): with one empty needle the start state loops where the dead-state clause would have it die.
    - *Session 242's counts, hashes and times are history.* Each task records its own.
  - **Where the revised PLAN.md and this entry govern over A-37** (A-37 stays as written: it is the record of session 242).
    - "ten tasks": eleven, with P18.6h-prep.
    - "If P18.6h's gate fails, the session stops and reports, because P18.6i's text needs P18.6h's constructor": superseded. The constructor
      and the builder are P18.6h-prep's, and P18.6i runs on the retained tree, which is P18.6h-prep alone if P18.6h was dropped.
    - "Rule 1 has three obligations in this step, and the third has no 'new equals old'": the third now has a proved part (the extraction,
      P18.6i step 4, with P18.6h-prep's contracts) and the tested link, which the user accepted above.
    - "which both entries guarantee before they build (`Choice.new`'s guard; `RabinKarp.new` inside `ahoCorasickNew`)": both callers now
      build the Rabin-Karp searcher first and give it to `Choice.fromRabinKarp`.
    - "P18.6a to P18.6g add modules that `Leangrep.lean` does not import until P18.6h": until P18.6h-prep.
    - "the closing task merges by rule 5 without asking again": it still does not ask, but the merge is made in the integration worktree and
      `main` is fast-forwarded to it by the coordinator.
  - **My readings, not the user's words.**
    - **Rule 1 of Phase 13 where no statement is printed.** P18.6h-prep, P18.6h and step 4 of P18.6i give their theorems in prose (only
      `fromRabinKarp` is printed). The worker writes the statements, and the coordinator reads each against the prose before the task counts
      as done: every haystack and every span; no hypothesis but `RabinKarp.new needles = some rk`; the relation of step 4 does not call the
      extractor. From then on those statements are fixed for the tasks after it.
    - **The blocks of P18.6d and P18.6f marked "compiled as printed" were edited after they compiled** (`hne`). A worker for whom one does
      not compile stops and asks (Phase 13 rule 2); it does not go back to the old signature.
    - **The answer to Q-41 is recorded on `main` before the step is cut**, so that the step's worktree has it from its first commit.
    - **PLAN.md is committed as the user left it.** Not one line of it is this session's; sentences of other documents that still describe
      session 242's plan (A-37, PROGRESS.md session 242, PR-27) are history and are not rewritten.
  - Statuses: PR-27 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38, Q-39 and Q-40; numbering continues from Q-42.

### Answers from the user (2026-11-27)

- **A-39 (PLAN.md P18.6i2; the budgets of P18.6h-prep; D-026; during the orchestrated run of P18.6, session 254).** The coordinator verified
  P18.6i (retained: its gate holds, PROGRESS.md session 253) and reported what no gate could see. P18.6i gives every plain alternation of
  3,000 literals or more to `Choice.fromRabinKarp`, which above its byte budget (262,144 needle bytes after P18.6h-prep's calibration; the
  plan had started at 1,048,576) returns the rolling scan, and as the whole search of a pattern that scan is many times slower than the regex
  engine the pattern had before P18.6i: on `one.txt` with `-c -F -f LIST`, 27,000 words (262,423 needle bytes) took 4.59 s against 0.40 s
  before P18.6i (medians of 7; rg 0.05 s), while 24,000 words (247,262 bytes, under the budget) went from 0.39 s to 0.21 s. The largest
  benchmark list, `words10k`, is 117,033 bytes, so every gate passed with the fallback in place. The coordinator asked what should happen above
  the budget before P18.6j, with four options (raise the budget and keep the engine above it; keep the engine above it only; raise the budget
  only; keep the plan as written). The user chose "Raise budget + keep engine (Recommended)": "Raise the byte budget to 1 MiB (the plan's
  starting value) and, in P18.6i only, use Aho-Corasick when the builder returns it and otherwise stay on today's regex engine. No slowdown
  against main at any size. Costs: one follow-up task with its own gate before j; D-026 closes only within the budget (an over-budget list
  under --regex-size-limit 0 still exits 2); worst admitted build about 0.49 s and 188 MB for adversarial unshared needles."
  - **My readings, not the user's words.**
    - **The follow-up task is P18.6i2**, between P18.6i and P18.6j. Its text in PLAN.md is the coordinator's: the port text and the two new
      theorem statements were typechecked on P18.6i's tree, and the five differential cases were run by hand on rg, on the tree before P18.6i
      and on P18.6i's candidate before they were written. P18.6j integrates the tree after it.
    - **"Stay on today's regex engine"** is read as: above the budget `Pre.fromAlternationLiterals` gives none, and `strategyNew` goes on
      exactly as it did before P18.6i (`Core`, with whatever prefilter it had). The extraction, the Rabin-Karp searcher and the sum of the
      needle bytes are computed before that is known; the task measures that cost on a list over the budget (not more than 8% over the tree
      before P18.6i).
    - **P18.6h's caller keeps the rolling scan above the budget**: for a prefilter that is what `main` runs today, so nothing is lost there,
      and the higher budget only moves more sets to Aho-Corasick.
    - **The gate of P18.6i2 is rule 3 alone.** It corrects P18.6i and rides with it (rule 4: "preparation may pass rule 3 alone and rides
      with the task that uses it"); what it gains is above every benchmark case, so the task carries a measurement of four lists with its own
      "done when" line in place of a target.
    - **1 MiB is the worst case P18.6h-prep measured**, not a new measurement: `weak-1048576` (16,384 needles of 64 bytes that share almost
      nothing) builds in 0.49 s and peaks at 188 MB. Word lists are far below that (the 100,000 words of the measurement are 895,042 bytes).
    - **D-026 is closed up to the budget only**, and the divergence above it (rg searches under `--regex-size-limit 0`, the port exits 2, as
      it did before P18.6i) goes back into TESTING.md "Known divergences".
  - Statuses: PR-27 "proposed". Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38, Q-39 and Q-40; numbering continues from Q-42.
- **A-40 (D-014; session 256, in reply to an assessment of a colleague's review of `e40cf48`).** The assessment asked "Is macOS a target?", said
  that D-014 and CLAUDE.md say Linux only and that PR #2 (`64cae87`, "Build and run on macOS") left no record in this file, and recommended
  "builds, best effort": a build-only macOS job and nothing more. The user's answer: "macOS is a target."
  - **My readings, not the user's words.**
    - **D-014's "Linux only" no longer binds new work**: the port is to build, pass its tests and agree with rg on macOS as well as on Linux.
      The recommendation of a build-only job was not taken. What "a target" covers beyond that is Q-42.
    - **No document that states the current state is changed, and nothing is planned**: CLAUDE.md, README.md, CONTRIBUTING.md, SCOPE.md,
      PLAN.md and the workflows still say Linux only, which is true of what is built and tested today. They change with the tasks that make
      it false.
    - **Nothing about macOS has been run in a session**: this machine is Linux and `gh` was not authenticated (HTTP 401), so neither a macOS
      build nor a CI result was seen. The first task is therefore a macOS CI job and a way for a session to read its result; no task text
      can be checked before that.
    - **What the code shows, read and not run** (`grep -rn '/proc/' Leangrep`). Without `/proc`: the arguments and the environment fall back
      to Lean's lossy decoding (`Os.IO.argsOs`, `getEnvOs`), the working directory to `IO.currentDir` (`currentDirOs`); a path with an escape
      character cannot be opened (`openReadShim` opens `/proc/self/fd/N`); a standard stream closed at start is not detected
      (`Cli.closedAtStart`, as PR #2 left it); `--sort modified` and `--sort accessed` are rejected (`SortMode.supported` probes
      `/proc/self/exe`, and `HiArgs` calls it with no other path). `scripts/difftest.sh` uses `mv -T`, `timeout -k` and `/dev/full`.
    - **What the review reports, not verified here**: eight suites (`searcher-mod`, `ignore-dir`, `walk`, `walkdir`, `flags-hiargs`,
      `flags-config`, `cli-pattern`, `os`) crash on macOS because APFS refuses file names that are not UTF-8, and the self-test of
      `scripts/difftest.sh` fails there.
  - Statuses: D-014 amended (a pointer line there). New open question: Q-42. Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38, Q-39, Q-40
    and Q-42; numbering continues from Q-43.
- **A-41 (PLAN.md Phase 19; CLAUDE.md "Code conventions", the Allowed item; A-24; PLAN.md Phase 13 rule 7 and Phase 18
  rule 5; session 257).** The user asked how hard it would be to replace all or most `partial def`s by `termination_by`, and
  was told: of 83, about 45 go with fields named in a pattern or an index measure, about 18 need a lemma or a guard, 12 a
  restructure (the PikeVM's epsilon closure, the lazy DFA's search loops and its cache), and 5 read unbounded input and stay
  partial; `while` loops unfold in this toolchain, against PLAN.md's note. The user answered: "ok I want you to create a plan
  to modify the ones that are possible (all except the last) into PLAN.md. the goal is to have as little partial functions as
  possible, so that we can heavily optimize the code wherever possible. Make sure to be descriptive, so that a weaker agent can
  get the plan phase it will be working on and do the job correctly".
  - **My readings, not the user's words.**
    - **"All except the last"** is the last group of that answer: `Walkdir.next`, `Ignore.Walk.next`, `Core.Haystacks.next`,
      `Cli.patternsFromRead` and `Util.Iter.collect`. They stay `partial`; Phase 19 makes the other 78 total.
    - **"As little partial functions as possible"** is read as: no `partial def` but those five, and every other definition
      unfolds (an `eq_def` or `eq_1` that `LeangrepProofs/Totality.lean` names). It is not read as "every one with a
      termination proof": where a measure needs lemmas the port does not have, the plan uses `partial_fixpoint` (the PikeVM's
      four loops: they unfold, termination is not proved), a `repeat` loop (`Globset.Parser.parse`, whose position is in its
      state) or fuel with a `ponytail:` comment (`Core.Flags.Parser.parse`, `Hir.alternation`). PLAN.md Phase 19's second
      table lists each definition's technique. Q-43 asks whether those should get measures.
    - **Bodies change** where the plan prints it (fields named in patterns, `attach`, guards whose other branch is never taken,
      `Prop` arguments, helpers for a lemma to name, fuel, the lazy DFA's recursion removed). None can be proved equal to the
      `partial` original, which does not unfold; the evidence is the four commands with unchanged counts, and a probe run in
      which each never-taken branch was a `panic!` and none fired (PROGRESS.md session 257).
    - **What it amends.** A-24's "`partial def` stays allowed everywhere a Phase 13 task does not name the definition": from
      P19.1, a `partial def` is allowed only where `scripts/partial-allowed.txt` lists it, `scripts/lint.sh` checks it, and
      CLAUDE.md's Allowed item says so (P19.1's patch changes it). Phase 13 rule 7 ("same body, plus `termination_by` and
      `decreasing_by`") binds Phase 13 tasks; a Phase 19 task's change is its printed patch. Phase 18 rule 5 (a `partial def`
      made total rides with its fast path on a step's branch) binds Phase 18 steps; Phase 19 commits to `main` directly (D-019)
      with no speedup to show, and its timing gate is Phase 18's rule 3 alone (no regression).
    - **Order.** Phase 19 stands after Phase 18 in file order. It shares no file with P18.3b, Phase 18's one open task
      (`Leangrep/Searcher/Core.lean`), so the two may run in either order; by the file order P18.3b comes first.
    - **The note on `while`** in Phase 13's proof patterns was wrong: `Lean.Loop.forIn_eq_of_monadTail` unfolds a `while` or
      `repeat` in any monad with `Lean.Order.MonadTail` (checked in `Id` and `StateT Nat (Except String)`). It is corrected
      in place, dated, because P19.8's `Globset.Parser.parse` relies on it.
  - Statuses: no proposal. Open questions: Q-19, Q-30, Q-31, Q-32, Q-34, Q-38, Q-39, Q-40, Q-42 and Q-43; numbering continues
    from Q-44.
- **A-42 (the review's step 0; Q-30, Q-31, Q-32, Q-34, Q-38, Q-39, Q-40; P18.3b; PR-25; session 256, continued, after session 257's
  commits).** The session explained each open performance question with a recommendation, and what the review's "step 0" is. The user's
  words, one line for each:
  - Step 0: "about step 0 - sure we can do the falsification run".
  - Q-31: "sure we can go with the recommendation".
  - Q-32: "we can do the recommendation, but we're already planning a phase to make most functions total in the repo so we can consider 2
    as accepted together with the new phase".
  - P18.3b ("P18.3" in the user's line): "sure we can let it ride with PR-25".
  - PR-25: "we'll make a planning session later."
  - Q-30: "yes sure".
  - Q-34: "close as overtaken since P18.6h already did that".
  - Q-39: "close as overtaken".
  - Q-38: "lets approve it but lets do it later, we can get better gains with other changes".
  - Q-40: "we will probably port that as well but later. what other strategies are we missing from ripgrep that may increase performance?"
  - **The recommendations those lines answer** (the session's, as the user read them).
    - Q-31 (PR-21): candidate 4 (a direct path for a plain printed line, proved equal to `StandardSink.matched` under its configuration)
      yes, with a prototype first; candidate 3 (the end bound in `Input`, an `Api` change) together with the search-entry work;
      candidates 1 and 2 (the stdout block buffer, `DrainSink`'s drain after every event) no.
    - Q-32 (PR-22): candidate 1 (the lazy DFA's search progress as plain fields) yes; candidate 3 (`memchr` and `memrchr` returning a
      number) "if you allow the C signatures to change"; candidates 2 and 4 only after a prototype shows more than rule 4's 8%.
    - P18.3b: its predicted gains are 6.8% and 8.0% on its two targets (session 222, the old protocol) against a bar of more than 8%;
      let it ride with PR-25's step and do not build it alone.
    - Q-30: yes (an attribute changes no definition). Q-34 and Q-39: close as overtaken. Q-38: leave it. Q-40: no.
  - **My readings, not the user's words.**
    - **Step 0 is accepted and not planned.** It is the review's "falsification run" of literal extraction: the statement that
      extraction is sound, in the three forms its callers need (PR-14 candidate 3: every match starts with one of the prefix literals;
      an exact sequence is exactly the strings matched, for `Pre`; every matching line contains an inner literal), run as an executable
      check over many patterns with the regex engine, prefilters off, as the judge. One session, no port change, counterexamples or
      counts at the end. It needs a task with printed text in PLAN.md before a session takes it. **It does not choose the next proof
      round**: the review proposes the soundness of extraction first, PR-20's candidate 5 (a semantics for the NFA, the PikeVM proved
      against it) is the standing "next proof project" (A-29 answer 2), and the user was told so and has not chosen.
    - **Q-30 is answered yes**: Phase 18 rule 1 asks nothing of a task that only adds attributes.
    - **Q-31 as recommended.** PR-21's candidate 4 is accepted with a prototype first (its gain is not known); candidate 3 is accepted
      as part of the step of PR-25, whose planning session places it; candidates 1 and 2 are rejected. None is planned.
    - **Q-32.** Candidate 1 is accepted. Candidate 2 (the forward loop without the `Scan` record and with the match unboxed) is accepted
      "together with the new phase": Phase 19 (A-41) makes `fwdLoop` and `fwdAfter` total, which the rewrite needs; the rewrite itself
      comes after Phase 19, as a task of its own under Phase 18's rules 1, 3 and 4, and the recommendation's "only after a prototype"
      no longer applies to it. It still applies to candidate 4. **Candidate 3 is read as allowed, to be confirmed**: the
      recommendation was conditional on the user allowing the C signatures to change, and the answer accepts the recommendation without
      naming the condition. The change touches the two functions of `c/leangrep_memchr.c` and their six Lean signatures and adds no C
      function (rule 9 and A-26's "the `memchr` family only" stand). The session that plans it prints the C change and asks before it
      writes the task. The other half of Q-32 (the order of P18.3 and P18.2) was overtaken by the merges.
    - **P18.3b is not built alone.** It rides with the step of PR-25: PLAN.md's P18.3b says so in its "Depends on", so a session skips it,
      and the next task by PLAN.md's rule is P19.1. This amends A-35's order ("then P18.3b's late path") and A-41's sentence "by the
      file order P18.3b comes first".
    - **PR-25 stays "accepted in principle, not planned"**: the user plans it in a session of their own, later. Its step takes P18.3b,
      PR-21's candidate 3, and whatever of PR-22 that plan names.
    - **Q-34 and Q-39 are closed as overtaken**: P18.6h searches more than 64 needles with Aho-Corasick (session 252), and P18.5 ran
      with a gate for each of its two rewrites and both passed (sessions 239 and 240).
    - **Q-38 is answered against the recommendation**: the decoder that reads one section of an embedded Unicode table is approved, for
      later, and not planned. Not said: which guard it gets (the suite `syntax-unicode` in place of rule 1's theorem, or a theorem
      relative to a hypothesis on the embedded text). The session that plans it asks.
    - **Q-40 is answered against the recommendation**: the contiguous NFA "probably", later; not planned. "That" is read as the
      contiguous NFA (PR-27 item 1); the anchored automaton (item 4) was not named.
    - **The user's question** (which strategies of ripgrep the port lacks) was answered in the session; PROGRESS.md "Session 256,
      continued" has the list with its sources. No proposal was written for it.
  - Statuses: PR-21 and PR-22 "answered, A-42" (their headers say what of each); PR-26 item 1 and PR-27 item 1 accepted for later; PR-25
    unchanged. Q-30, Q-31, Q-32, Q-34, Q-38, Q-39 and Q-40 are answered here and leave the list. Open questions: Q-19, Q-42 and Q-43;
    numbering continues from Q-44.
- **A-43 (PLAN.md "Needs planning"; the dense DFA in `meta`; session 256, continued).** The session listed six things ripgrep has that
  the port lacks, numbered 1 to 6 (PROGRESS.md "Session 256, continued": 1 the one-pass DFA and the bounded backtracker, 2 a dense DFA
  in `meta` for small regexes, 3 SIMD, 4 the reverse strategies, 5 Aho-Corasick's contiguous NFA and prefilters, 6 threads and memory
  maps), and recommended item 1 after a measurement and item 2 as "a one-session prototype". The user's answer: "ok lets make a plan
  for Item 2, and add the others into a later tier under a tag like "needs planning"".
  - **My readings, not the user's words.**
    - **"The others" are items 1, 3, 4, 5 and 6**, and the "later tier" is a section at the end of PLAN.md, "Needs planning", with one
      brief for each (NP-1 to NP-5) and no status marker, so that the next-task rule cannot pick one. SCOPE.md is not used: its tiers
      are for rg's flags. The placement and the names are mine. The other things that are accepted and not planned (step 0 and the
      rest of A-42, the macOS job of A-40, PR-25) stay where they are recorded and are not copied there.
    - **"A plan for Item 2" is a planning session of Phase 18's kind**, held in this session: measure first, and write tasks in exact
      text only if a measurement supports them (Phase 18 rule 4 asks a gain of more than 8% on an eligible case, and rule 3 no
      regression; PR-23 is the precedent of an item "measured and not planned"). The session told the user, before measuring, that its
      own description of item 2 as "wiring only" was wrong: the port's dense search (`Dfa/Search.lean`) has no prefilter branches and
      is a generic loop with checked reads, which PR-11 measured at 28 ns a byte in session 147.
  - Statuses: none changed. Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-44.
- **A-44 (Q-44; PR-28; PLAN.md NP-6; session 256, continued).** The session reported the measurement of the dense DFA in `meta`
  (PR-28), said that it had written no task, and put Q-44's three choices: leave it as measured and not planned (the recommendation), plan
  a narrow form, or plan it with rg's limits after a faster determinizer. The user's answer: "ok lets add it to the "needs planning"
  tier as well in this case. I do want to port it but it needs to be fast".
  - **My readings, not the user's words.**
    - **None of the three choices as put**: the port of the dense DFA into `meta` is wanted, and it is not planned now. It is NP-6 in
      PLAN.md's "Needs planning" section, a brief with no status marker, like the five before it.
    - **"It needs to be fast"** is read as three things a prototype has to show before a planning session writes tasks: the dense
      search at least as fast a byte as the lazy DFA's (27 ns against 1.6 to 1.8 today); no case slower at start-up (a build that fails
      costs 31 to 39 ms today); and a gain by Phase 18's rule 4. NP-6 lists what that takes (a proved fast scan, the cost of a failed
      build, the prefilter, globset, the new hypothesis in four fixed theorems, the suites that assert a lazy DFA). The user did not
      name a number.
    - **Not decided**: whether the port keeps rg's limits (which needs a faster determinizer) or takes limits of its own (a recorded
      difference); and the new field in `Hyp` and its three siblings. Both are put to the user with the plan, when there is a prototype.
    - **The order against PR-22's candidates 1 and 4** (the same entry cost, on the lazy path) was the session's recommendation and was
      not answered; NP-6 notes it for whoever orders the work.
  - Statuses: Q-44 answered here and off the list. PR-28 "measured; wanted, and not planned until it is fast (A-44): PLAN.md NP-6". Open
    questions: Q-19, Q-42 and Q-43; numbering continues from Q-45.
- **A-45 (PR-29, PR-30, PR-31; Q-45, Q-46; PLAN.md Phase 20, NP-7; session 272, a planning session).** The user, first:
  "This is a planning only session. I want you to check our regex-engine and to add to PLAN.md sessions that prove the engine is
  correct. We may use ./reference/lean-regex as reference, but cite the proofs that were taken from there appropriately. Lets focus
  on the most important properties first, so get me a list of which are the important properties we need to check before writing the
  plan itself." The session surveyed the engine and lean-regex and listed the properties in three tiers with four questions (PR-29
  has the list). The user's answers: "1. lets do HIR over bytes 2. lets do all A tier. 3. lets do it later 4. yes make sure to add a
  comment with PRIMARY_SPEC at each primary theorem for the properties described. this is a planning only session, so just update
  PLAN.md with the required information for weaker agents to be able to implement the code without issues. You may also update the
  other markdown files."
  - **The answers, to the four questions as put.**
    1. The specification is the HIR over bytes.
    2. All of tier A now.
    3. Tier B, which match and captures, later: PLAN.md NP-7.
    4. Yes to small gated port changes, as Phase 13 rule 7 allows.
  - **My readings, not the user's words.**
    - **"Planning only".** No file under `Leangrep/`, `Tests/`, `LeangrepProofs/` or `scripts/` changed in the repository. What the plan
      needs there is printed in PLAN.md as patches (P20.1, P20.6, P20.15). Each was applied and run in scratch worktrees; PROGRESS.md
      session 272 has the counts. The session commits markdown only.
    - **Answer 4 does not cover the two port changes the plan found.** The question named "a measure argument on a loop, removing
      `private`". The plan needs `Hir.eqb` in place of a derived `==` (PR-30: Lean's derived `BEq` on `Hir` is `opaque`), and the
      PikeVM's half search in `searchHalfNofail` (PR-31: not Rust's structure). Each is put to the user (Q-45, Q-46), as PR-16 was, and
      the tasks that need it wait.
    - **A6 proves less than the list said.** The list said A6 turns `HypHalf.agrees` into a theorem. That `agrees` is an equality of ends
      with the PikeVM, which is a priority fact (tier B). The plan proves instead that the lazy DFA's answer meets the specification,
      which is all the line theorems need; `Hyp.agrees` and `HypHalf.agrees` stay as they are (NP-7).
    - **Scope limits the statements carry.** These came out of writing and running the statements, not out of the answers:
      - every statement needs a well-formed HIR (`Hir.WF`): three hand-built HIRs made the engine and the specification disagree;
      - the translator's output is well formed only as a tested hypothesis (`TranslatesWF`);
      - anchored and earliest half searches, `utf8Empty = true`, and match kinds other than leftmost-first are outside;
      - the closing theorems stop at the matcher's calls (`findCandidateLineWindow`, `shortestMatchAt`); the searcher above them is
        NP-7.
    - **"PRIMARY_SPEC".** One comment line on each of seventeen theorems, in a fixed form (Phase 20 rule 2), counted by P20.21.
    - **"Cite the proofs".** Phase 20 rule 3: a header line naming the lean-regex file, commit and licence in each module that follows
      one, and a doc-comment line on each theorem that follows a named one. Nothing can be copied (Mathlib, `module` syntax).
  - Statuses: PR-29 "accepted (A-45): PLAN.md Phase 20 and NP-7". PR-30 and PR-31 "proposed" (Q-45, Q-46). Open questions: Q-19, Q-42,
    Q-43, Q-45 and Q-46; numbering continues from Q-47.
- **A-46 (Q-45, Q-46; PR-30, PR-31; PLAN.md P20.6, P20.15, NP-7; 2026-11-27, the coordinator of the Phase 20 run, in the dedicated
  worktree `phase20`).** The coordinator put Q-45 and Q-46 to the user at the start of the run. The user's answer: "Q-45: yes, but we
  have another agent checking if there is another way of checking == using DecidableEq. You don't need to care about this, just add to
  PLAN.md that we should change this in the later tier / Q-46: yes, but also make sure to add to the later tier that we need to change
  this after implementing tier B".
  - **The answers.** Q-45: yes, P20.6's patch (`Hir.eqb`) is applied as printed. Q-46: yes, P20.15's patch (`PikeVM.searchHalf` in
    `searchHalfNofail`) is applied as printed. Both are still timed by Phase 19's gate (Phase 20 rule 4).
  - **My readings, not the user's words.**
    - **Both changes are for now.** Each is to be undone in the later tier (PLAN.md NP-7, "Phase 20's port changes, undone"):
      `Hir.eqb` gives way to a comparison through `DecidableEq` (or whatever the other agent's work finds) once one exists that a proof
      can read, so that `liftCommonPrefixGo` compares with `==` as Rust does; `searchHalfNofail` goes back to Rust's form (the whole
      search, the start dropped) once tier B has proved the capture slots of the PikeVM's search. Each undo keeps the theorems of
      Phase 20 compiling (Phase 13 rule 6).
    - **The other agent's work on `DecidableEq`** does not hold up this run: P20.6 to P20.9 go ahead with `Hir.eqb`.
  - Statuses: Q-45 and Q-46 answered here and off the list. PR-30 and PR-31 "accepted (A-46), for now: undone in the later tier, PLAN.md
    NP-7". Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-47.
- **A-47 (Q-47 to Q-53; PR-32 to PR-38; PLAN.md P20.13h, P20.13j, P20.13m, P20.13p, P20.13q, P20.13t, P20.14, P20.16, P20.17c,
  P20.17e, P20.17f, P20.18, P20.19; 2026-11-28, the coordinator of the Phase 20 run, in the dedicated worktree `phase20`).** The
  coordinator put each question to the user as it was written (sessions 287 to 315). The user's answer: "Q-47 to Q-53: option A for
  all".
  - **The answers.** Option A of each proposal, as its text in this file gives it:
    - **Q-47 (PR-32).** `Compiler.compile_spec`'s unanchored conjunct (P20.14) bounds the start:
      `∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e`; the check
      `compile_spec/unanchored` runs start positions past the end in this form.
    - **Q-48 (PR-33).** `Utf8Compiler.OpenOn`'s third conjunct (P20.13h's printed definition, compiled in
      `LeangrepProofs/RegexAutomata/Nfa/Thompson/Compiler.lean`) also says that node 0 has no transitions; `add_spec` (P20.13j) stays
      as printed.
    - **Q-49 (PR-34).** `LiteralTrie.WF` (P20.13m) gets a sixth field, `parent_unique`; `add_spec` and `forward_wf` stay as printed.
    - **Q-50 (PR-35).** `Builder.build_shape` (P20.13p) and `Builder.build_spec` (P20.13q) take `(hsz : b.states.size ≤
      StateID.LIMIT)`; P20.13t proves it of the compiler's builders.
    - **Q-51 (PR-36).** `PikeVM.search_spec` (P20.16) takes `(hsz : nfa.states.size ≤ StateID.LIMIT)` and, for its conjuncts 2 and 3,
      `hmono` (a prefilter's `find` never returns a start before the span's); P20.19 discharges `hmono` for the prefilters `Choice.new`
      builds and passes `hsz` from the compiler.
    - **Q-52 (PR-37).** `DFA.trySearchFwd_spec` (P20.18) claims that `Inv` is kept by unanchored searches only
      (`input.anchored = .no` moves before the preservation); P20.19's `Regex.CacheOf` constructors `searchHalf`, `isMatch`, `search`
      and `searchSlots` take `(hno : input.anchored = .no)`. No port change (option B, the guard in `fwdAfter`, is not taken).
    - **Q-53 (PR-38).** `Rep` (`LeangrepProofs/RegexAutomata/Util/Determinize.lean`) gets the field `prefix_last`; no printed theorem
      statement changes; P20.17e and P20.17f gain a clause in their "How".
  - **What the answers carry with them** (named in the proposals): two edits of compiled proof modules of earlier tasks (`OpenOn` and
    the proof of `new_spec` in `Compiler.lean`, P20.13h; the field of `Rep` in `Determinize.lean`, P20.17's part 2); the decidable
    forms and checks in `Tests/RegexSpec.lean` (`u8OpenB`, `repB`, `LiteralTrie.add_spec`, `compile_spec/unanchored`); the printed
    statements of tasks not started (P20.13m, P20.13p, P20.13q, P20.14, P20.16, P20.18, P20.19); and the text of P20.13h, P20.13t,
    P20.17c, P20.17e, P20.17f and P20.19. Nothing in the port changes: `leangrep` stays the same binary.
  - **How they are applied.** Two sessions of the run, each a fresh worker, each checked by the coordinator before the next task:
    the first applies Q-47 to Q-51 (blocks A1 and A2), the second Q-52 and Q-53 (block A6). Each writes the corrected statements into
    PLAN.md exactly and typechecks them (with `sorry`, as the planning sessions did), edits the two modules only where named, updates
    the checks, and replaces each task's line "Q-n answered (A-47) ..." by a session line once its statement is changed. What an
    option leaves loose is printed and checked by the applier: P20.13t's lemma that a compile that succeeds has at most
    `StateID.LIMIT` states (which P20.16 and P20.19 also use, through `hsz`), and `hmono` against P13.13's `Choice.find_sound_skip`
    with a check on the corpus. A task whose statement is not yet changed waits.
  - **My readings, not the user's words.** "Option A for all" takes each option A with everything its text says it changes, including
    the two edits of compiled modules of done tasks, which Phase 13 rule 1 and PR-33 leave to the user's word. P20.17's loop task (h),
    which waited for Q-52, and P20.17c9 to P20.17c12, which waited for Q-53, can now be written (by P20.17's part 4 and P20.17c2's
    part 2), on the corrected statements.
  - Statuses: Q-47 to Q-53 answered here and off the list. PR-32 to PR-38 "accepted (A-47), option A". Open questions: Q-19, Q-42 and
    Q-43; numbering continues from Q-54.
- **A-48 (Q-54 to Q-61; PR-39 to PR-46; PLAN.md P20.13q, P20.13t, P20.14, P20.16, P20.17c, P20.17c15, P20.17e, P20.17f,
  P20.17g, P20.17i, P20.18, P20.19; 2026-11-29, the coordinator of the Phase 20 run, in the dedicated worktree `phase20`).** The
  coordinator put each question to the user as it was written (sessions 323 to 346). The user's answer: "lets go with the
  recommended approach for all the open questions".
  - **The answers.** The recommended option of each proposal, as its text in this file gives it:
    - **Q-54 (PR-39), option X.** `PikeVM.search_spec` (P20.16) takes `hsz` and `hmono` with the bound `hay.size < USize.size`, and
      its conjuncts 2 and 3 take `input.haystack.size < USize.size`; P20.19's `CacheOf` constructors `searchHalf`, `isMatch`, `search`
      and `searchSlots` take `(hsz : input.haystack.size < USize.size)` (with A-47's `hno`); P20.19 prints `Choice.find_start_ge`.
    - **Q-55 (PR-40), option A.** P20.18's `hun` bounds the start: `∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ NFA.AcceptsFrom …`.
    - **Q-56 (PR-41), option A.** `Builder.build_spec` (P20.13q) takes `(hpn : b.startPatterns.size ≤ PatternID.LIMIT)` after `hsz`;
      P20.13t prints `Compiler.compileStarts_patterns`.
    - **Q-57 (PR-42), option A.** `Cache.Ok`'s `trans_ok` third disjunct also says the entry is not the quit ID.
    - **Q-58 (PR-43), option N1.** `Rep` gets the last field `noprefix` (after a recorded match, with an unanchored prefix, `recomp`
      does not hold the prefix's loop state); `next_rep` stands as printed.
    - **Q-59 (PR-44), option A.** `behindLook_sound` takes `(hsum : nfa.LookSummary)` after `k`, `epsStep_agree` takes
      `(hsz : nfa.states.size ≤ StateID.LIMIT)` after `hS`.
    - **Q-60 (PR-45), option A.** `start_look` and `startBuilder_rep` take `(hse : input.start ≤ input.end)` after `hv`.
    - **Q-61 (PR-46), option A.** `next_scratch` takes `(hsz : nfa.states.size ≤ StateID.LIMIT)` after `hwf`.
  - **What the answers carry with them** (named in the proposals): edits of two compiled proof modules (`Cache.Ok` in
    `Hybrid/Dfa.lean`; the field of `Rep` in `Util/Determinize.lean`, and the one added line in the proof of `rep_equiv`, P20.17f5,
    which builds a `Rep` with named fields); the decidable forms in `Tests/RegexSpec.lean` (`cacheOkB`, `repB`) and a new check
    `compileStarts_patterns`; the printed statements of tasks not proved (P20.13q, P20.13t, P20.16, P20.17c15, P20.17e, P20.17f,
    P20.18, P20.19) and the text of P20.14, P20.17c, P20.17e, P20.17f, P20.17g and P20.17i. Nothing in the port changes: `leangrep`
    stays the same binary.
  - **How they are applied.** As A-47's: two sessions, each a fresh worker checked by the coordinator before the next task. The
    first applies Q-54 to Q-56 (P20.13q, P20.13t, P20.14, P20.16, P20.18, P20.19: printed text and one check), the second Q-57 to
    Q-61 (block A6: the two modules, the two decidable forms, the printed text). Each replaces a task's line "Q-n answered (A-48)
    ..." by a session line once its text is changed; a task whose text is not yet changed waits.
  - Statuses: Q-54 to Q-61 answered here and off the list. PR-39 "accepted (A-48), option X"; PR-43 "accepted (A-48), option N1";
    PR-40, PR-41, PR-42, PR-44, PR-45, PR-46 "accepted (A-48), option A". Open questions: Q-19, Q-42 and Q-43; numbering continues
    from Q-62.
- **A-49 (Q-62; PR-47; PLAN.md P20.13t, P20.13t4, P20.14, P20.17d, P20.18, P20.19; 2026-11-29, the coordinator of the Phase 20
  run, in the dedicated worktree `phase20`).** The coordinator put Q-62 to the user when session 360 wrote it. The user's answer: "you
  may go with the recommendation".
  - **The answer.** PR-47's option B: `Compiler.compileStarts_size` and `Compiler.compileStarts_patterns` (P20.13t) take
    `(hwf : ∀ h ∈ exprs.toList, h.WF)`, `(hrevc : comp.config.getReverse = false)` and `(hrev : b0.reverse = false)`, and P20.17d's
    `compile_size` takes `(hwf : ∀ h ∈ hirs.toList, h.WF)` and `(hrevc : comp.config.getReverse = false)`, as PR-47 prints them; P20.18's
    `DFA.trySearchFwd_spec` gains `(hwfh : ∀ h ∈ hirs.toList, h.WF)` and `(hrevc : comp.config.getReverse = false)` (PR-47: its only user,
    P20.19, has them). Nothing in the port changes.
  - **How it is applied.** One session, a fresh worker checked by the coordinator: it writes the three blocks and P20.18's two binders
    into PLAN.md exactly, typechecks them, adjusts the text that says where the consumers get the bounds (P20.14, P20.19), and replaces
    each "Q-62 answered (A-49)" line by a session line.
  - Statuses: Q-62 answered here and off the list. PR-47 "accepted (A-49), option B". Open questions: Q-19, Q-42 and Q-43; numbering
    continues from Q-63.
- **A-50 (Q-63 to Q-68; PR-48 to PR-53; PLAN.md P20.17d, P20.17d2, P20.17g, P20.17g2, P20.17h, P20.17i, P20.17i2 to P20.17i4,
  P20.17k, P20.17m to P20.17o, P20.18, P20.19; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated worktree `phase20`).**
  The coordinator put Q-63 to Q-68 to the user in one set of four questions (Q-63 with Q-67, Q-65 with Q-66) when session 392 had
  written the last of them and no task of the phase was left that did not wait on one. The user chose, for each, the option marked
  recommended: "A: add hwf, hrevc" (Q-63, Q-67), "A: add hsz" (Q-64), "Both option A" (Q-65, Q-66), "A: no prefilter if anchored"
  (Q-68).
  - **The answers.** Every one is its proposal's option A, as the proposal prints it:
    - Q-63 (PR-48): `compile_prefixShape` and `compile_prefixLooks` take `(hwf : ∀ h ∈ hirs.toList, h.WF)` and
      `(hrevc : comp.config.getReverse = false)` after `hirs`.
    - Q-67 (PR-52): `compile_matchPids` takes the same two binders after `hirs`.
    - Q-64 (PR-49): `Cache.new_ok` takes `(hsz : dfa.nfa.states.size ≤ StateID.LIMIT)` after `hdfa`.
    - Q-65 (PR-50): `Cache.Ok` gets the field `rows_ne_dead` and `saver_ok` the conjunct `st ≠ State.dead`.
    - Q-66 (PR-51): `Cache.Ok.trans_ok`'s third disjunct gets `(∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1)`, and
      `Lazy.cacheNextState_spec` the binder `he` for it.
    - Q-68 (PR-53): `FwdInv.nostart`, `FwdMid.nostart` and `step_nostart`'s first conjunct take `anch = false →`; `FwdIn` gets the field
      `hapre` (`anch = true → dfa.config.getPrefilter = none`), the loop tasks that take the jump read it, and P20.18's
      `DFA.trySearchFwd_spec` gains `(hapre : nfa.startAnchored = nfa.startUnanchored → cfg.getPrefilter = none)`, which P20.19 supplies
      from the Core's construction (no prefilter for an always-anchored regex, as Rust's `meta/strategy.rs`).
    Nothing in the port changes.
  - **How it is applied.** Three sessions, each a fresh worker checked by the coordinator, in this order: the first writes the printed
    binders of Q-63, Q-64 and Q-67 into PLAN.md (no module changes); the second edits `Cache.Ok` (Q-65, Q-66) in
    `LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean`, `cacheOkB` in the tests, and `cacheNextState_spec`'s printed statement; the third
    edits `FwdInv`, `FwdMid` and `FwdIn` (Q-68) in the same module, `step_nostart`'s and P20.18's printed statements, and the text of the
    loop tasks and P20.19. Each replaces the "Q-6x answered (A-50)" lines of its questions by a session line.
  - **Addendum (session 394).** PR-49 said P20.17o's `fwdOut_new` has `FwdNfa.hsz`; its printed statement has only `hdfa`, so it is false for
    the same reason as `Cache.new_ok`. The coordinator put it to the user, who answered "Yes, add hsz": `fwdOut_new` takes
    `(hsz : dfa.nfa.states.size ≤ StateID.LIMIT)` after `hdfa`; P20.18 gives it `compile_size`.
  - Statuses: Q-63 to Q-68 answered here and off the list. PR-48 to PR-53 "accepted (A-50), option A". Open questions: Q-19, Q-42 and
    Q-43; numbering continues from Q-69.
- **A-51 (Q-69; PR-54; PLAN.md P20.17g2a to P20.17g2f; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated worktree
  `phase20`).** The coordinator put Q-69 to the user when session 403 wrote it. The user chose "A: tighten Cache.Ok (Recommended)".
  - **The answer.** PR-54's option A, as it prints it: in `Cache.Ok`, `trans_ok`'s first disjunct is
    `c.trans[i * dfa.stride + cls]! = dfa.unknownId`, the three clauses of `starts_ok` say `= dfa.unknownId` where they said
    `isUnknown = true`, and a new last field `pad` says every padding entry (`alphabetLen ≤ cls < stride`) of every row is
    `dfa.unknownId`. No printed theorem changes; `cacheOkB` in the tests gets the same clauses. Nothing in the port changes.
  - **How it is applied.** One session, a fresh worker checked by the coordinator, as session 395 for PR-50 and PR-51: it edits
    `Cache.Ok` in `LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean` and its doc comment, `cacheOkB`, and the "Q-69 answered (A-51)" lines of
    P20.17g2a to P20.17g2f (session 403 wrote them), which it replaces by a session line.
  - Statuses: Q-69 answered here and off the list. PR-54 "accepted (A-51), option A". Open questions: Q-19, Q-42 and Q-43; numbering
    continues from Q-70.
- **A-52 (Q-70; PR-55; PLAN.md P20.17g2d2, P20.17g2e, P20.17g2f, P20.17h, P20.17m; 2026-11-30, the coordinator of the Phase 20 run, in
  the dedicated worktree `phase20`).** The coordinator put Q-70 to the user when session 411 had revised PR-55 (the coordinator found the
  ok exit after a clear, which rules out option D). The user chose "B2: Held hypothesis (Recommended)".
  - **The answer.** PR-55's option B2, as it prints it (`.lake/p20/P20.17g2d/OptB2.lean`): a new definition `Cache.Held dfa c j` (the ID is
    an entry of `c.trans`, of `c.starts`, or a value of `c.statesToId`); `Lazy.cacheNextState_spec`, `DFA.nextState_spec` and
    `DFA.nextEoiState_spec` take the hypothesis `hheld` (a start-tagged `current`, or `sid`, is `Held`), and they and `DFA.startState_spec`
    conclude `Cache.Held dfa c' j` beside `Cache.IdOk` for the returned ID; `FwdInv` and `FwdMid` get the field `held` after `tags`.
    `Cache.Keeps` keeps its printed form. Nothing in the port changes.
  - **How it is applied.** One session, a fresh worker checked by the coordinator, as sessions 395 and 405: it adds `Cache.Held` and the
    two fields in `LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean`, writes the four statements into PLAN.md (P20.17g2's block and the
    pieces' blocks), adjusts the text that says where the loop gets `held` (P20.17h, P20.17m), and replaces the "Q-70 answered (A-52)"
    lines by a session line.
  - Statuses: Q-70 answered here and off the list. PR-55 "accepted (A-52), option B2". Open questions: Q-19, Q-42 and Q-43; numbering
    continues from Q-71.
- **A-53 (PR-56; PLAN.md P20.17l; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated worktree `phase20`).** Session 421
  found `final_flag` false as printed (PR-56); the coordinator put the fix to the user directly (no question number), who answered
  "Yes, add hpre": `final_flag` takes `(hpre : nfa.PrefixShape)` after `hsz`. Session 421 also found `eoiFwd_spec` false for the dead ID (`FwdInv.rep` is vacuous at a quit byte after the span, so
  `FwdInv` allows the dead ID with no record although the input has a match: `.lake/p20/P20.17l/EoiDead.lean`); the coordinator put it
  to the user, who chose "sid untagged": `eoiFwd_spec` takes `(hnd : sid.isTagged = false)` after `hinv` (rather than
  `sid ≠ dfa.deadId`); the loop tasks P20.17n and P20.17o call it with an untagged ID and handle a tagged one at the span's end
  separately. Nothing in the port changes; no other statement changes
  (`eoiFwd_spec` has `FwdNfa.hpre`). Open questions unchanged; numbering continues from Q-71.
- **A-54 (PLAN.md Phase 20 rule 2, P20.21; 2026-11-30, the user, applied by the coordinator in session 422 on `main`).** The
  user asked that every primary-spec marker be spelled `primary-spec`, because the new version of probe-lean requires it. probe-lean
  (its PR #167, `docMarksPrimarySpec` in `ProbeLean/Analysis.lean`) marks a declaration as a primary spec when its *docstring*
  contains the whole word `primary-spec`; the line comment `-- PRIMARY_SPEC (` that Phase 20 rule 2 prescribed (session 272, A-45)
  is no docstring, so probe-lean never saw it. The marker is now the first line of the theorem's doc comment,
  `/-- primary-spec (<block>): <sentence> -/` (a theorem with a doc comment of its own keeps its text after that line), and P20.21
  counts `grep -rn '^/-- primary-spec (' LeangrepProofs`. Applied to the eleven proved primary theorems, to every printed block of
  PLAN.md (the six of P20.18 to P20.20 included) and to rule 2; the sentences are unchanged. Nothing in the port changes, and no
  statement changes. Open questions unchanged; numbering continues from Q-71.
- **A-55 (PR-57; PLAN.md P20.17m, P20.17n, P20.17o; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated worktree
  `phase20`).** Before dispatching P20.17m the coordinator found `fwdAfter_spec`, `fwdLoop_spec` and `fwd_spec` false for an anchored
  input (PR-57: the prefilter restart writes a start-tagged ID of an anchored start state, so `FwdOut` fails;
  `.lake/p20/coord/AnchRestart.lean`) and put the fix to the user directly (no question number), who chose "A: add hno
  (Recommended)": the three take `(hno : input.anchored = .no)` after `hanch`. Applied in session 423 by the coordinator: the
  printed blocks of PLAN.md P20.17m and P20.17n, and a session line in each of P20.17m, P20.17n and P20.17o (which passes its `hno` to
  `fwd_spec`). `FwdLoopOk`, `FwdInv`, `FwdMid` and the port do not change; no proved theorem changes. Open questions unchanged;
  numbering continues from Q-71.
- **A-56 (Q-71; PR-58; PLAN.md P20.17h, P20.17m, P20.17n, P20.17o; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated
  worktree `phase20`).** The user's review of 2026-11-30 (PLAN.md "Phase 20 review findings", the P20.17m–n item) found `FwdLoopOk`
  false at the dead ID on a quit byte; session 424 wrote PR-58 and Q-71 (and found the same hole in `FwdMid` at the exits that stop before
  the byte at `k + 1`). The coordinator reran its evidence (identical outputs; `DfaA.lean` exit 0) and put Q-71 to the user, who chose
  "A: dead + exits fields (Recommended)".
  - **The answer.** PR-58's option A, as it prints it (`.lake/p20/P20.17m/DfaA.lean`): `FwdInv` gets the last field `dead`
    (`input.Valid ∧ input.anchored = .no → sid = dfa.deadId → FwdPost dfa.nfa input mat`); `FwdMid.rep` takes `sid ≠ dfa.deadId →` after
    `sid.isQuit = false →`; `FwdMid` gets the last field `exits` (the claims of the dead exit, the `earliest` match exit, the start-tagged
    exit whose prefilter finds no candidate, and the jump to a candidate); `scanFwd_aux` builds `dead` (three lines). No printed
    statement changes its text; the nine lemmas of PR-58's table (`step_dead_post`, `step_match_some`, `step_start_none`,
    `step_start_jump`, `start_dead_post`, `entry_jump_rep`, `jump_rep_univ`, `eoiFwd_dead`, `eoiFwd_spec_tagged`) become printed
    statements of P20.17n's and P20.17o's subtasks. Nothing in the port changes.
  - **How it is applied.** A fresh worker checked by the coordinator, as sessions 395, 405 and 413: the two definitions and
    `scanFwd_aux` in `LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean`, `loopTrace`'s decidable `FwdInv`/`FwdMid` and a regression check
    (the review's example must be excluded) in `Tests/RegexSpec.lean`, the definitions' text in PLAN.md P20.17h, the nine statements as
    subtasks of P20.17n and P20.17o with their checks, and the "waits Q-71" lines replaced by session lines.
  - Statuses: Q-71 answered here and off the list. PR-58 "accepted (A-56), option A". Open questions: Q-19, Q-42 and Q-43; numbering
    continues from Q-72.
- **A-57 (PR-59; PLAN.md P20.17n3, P20.17n4, P20.17n5; 2026-11-30, the coordinator of the Phase 20 run, in the dedicated worktree `phase20`).**
  Session 431 found `step_start_none` (P20.17n3) false as printed, and `step_start_jump` (P20.17n4) with it (PR-59): `hj : j.isStart = true` and
  `NextRes` do not say the start tag is the cache's, since `Cache.IdOk` does not read the start bit, so `j0.toStart` of a real non-start ID
  met every hypothesis. The coordinator reproduced it (`.lake/p20/coord/ForgedStart.lean`, `ForgedStart.out`) and put the fix to the user
  directly (no question number), who chose "A: hU, the UStart state (Recommended)": both statements take
  `(hU : dfa.UStart (dfa.getCachedState c j))` immediately after `(hj : j.isStart = true)`; P20.17n5 gives it from `FwdMid.held`,
  `FwdMid.tags` and `held_ustart` (`Hybrid/Search.lean`). Applied in session 431 by its worker: the two printed blocks and session lines in
  PLAN.md, PR-59 here, the checks `step_start_none` and `step_start_jump` of `Tests/RegexSpec.lean` test `uStartB` of the state of `j` (their
  counts do not change). Nothing in the port changes; no proved theorem changes. Open questions unchanged; numbering continues from Q-72.
- **A-58 (Q-72, Q-73; PR-60, PR-61; PLAN.md P13.25 to P13.27, P20.19, P20.20, the Phase 20 introduction; 2026-12-01, the coordinator of
  the Phase 20 run, in the dedicated worktree `phase20`).** The user's review of 2026-11-30 (PLAN.md "Phase 20 review findings") found
  P20.19's `TwoWayAgrees` false and two gaps in P20.20; session 437 wrote PR-60 and PR-61 (and found the review's repair of `TwoWayAgrees`
  false too without a bound on the haystack: `memchr` reads `stop.toUSize`, `.lake/p20/R20/Oversized.lean`). The coordinator reran its
  evidence (identical exits, no `sorryAx`) and put Q-72 and Q-73 to the user, who chose "A: bounded, fix Phase 13 (Recommended)" for Q-72
  and "A: bounds + hsz + bridge (Recommended)" for Q-73.
  - **The answers.** PR-60's option A, as it prints it: `TwoWayAgrees` quantifies over needles (`0 < needle.size`, `h.size <
    USize.size`, `(Memchr.memmem.Finder.new needle).find h start stop = Memchr.memmem.findNaive h needle start stop`), the lemma
    `TwoWayAgrees.hTW` gives the local `hTW`, and the local `hTW` of the three proved Phase 13 theorems `Choice.find_memmem_exact` (which
    also gains the binder `hsz`), `Choice.find_exact` and `Choice.find_sound_skip` takes the same bound (`.lake/p20/R20/PrefilterBdd.lean`
    is the typechecked module), as does `Choice.find_start_ge`'s. PR-61's option A for both points: the `.candidate i` branch of
    `RegexMatcher.findCandidateLineWindow_spec` gets `pos ≤ i ∧ i ≤ hay.size ∧`, each of `RegexMatcher.CacheOf`'s five search constructors
    gets `(hsz : hay.size < USize.size)`, and `RegexMatcher.CacheOf.bridge` is printed in P20.20. Nothing in the port changes.
  - **How it is applied.** A fresh worker checked by the coordinator, as sessions 426 and 427: the three Phase 13 statements in
    `LeangrepProofs/RegexAutomata/Util/Prefilter.lean` (their proofs one token each) and every PLAN.md block that prints them (P13.25 to
    P13.27), P20.19's and P20.20's printed blocks and text, the introduction's list of tested hypotheses, `matcherTests`' candidate oracle
    and its negative control in `Tests/RegexSpec.lean`, and the "waits Q-72"/"waits Q-73" lines replaced by session lines.
  - Statuses: Q-72 and Q-73 answered here and off the list. PR-60 and PR-61 "accepted (A-58), option A". Open questions: Q-19, Q-42 and
    Q-43; numbering continues from Q-74.
- **A-59 (Q-74, Q-75, Q-78; PR-62; 2026-12-01, the user, in the session that wrote PR-62, session 453).** The user answered three of
  PR-62's five questions and asked for more explanation of the other two.
  - **Q-74: "yes".** A performance round is planned from PR-62's items 1 to 6, in that order (lazy start-up constants; the line count
    eight bytes a step; an entry into the matcher that allocates nothing; the searcher's round without the monad's cells; the match
    iterator; the printing sinks), with item 8's probe beside them. As the question said: each step is planned in a session of its own,
    with exact text, before any implementation (A-29 answer 11), items 1 and 2 first, items 3 and 4 as one step.
  - **Q-75: "sure"**, to the recommendation as printed: rule 9 is lifted for a `read(2)` in the shim if PR-62's item 9 is planned (the
    Lean body the definition, a suite comparing, as A-26); not for a C line count (item 2 stays in Lean); SIMD was not asked and is not
    granted: item 8's probe of the whole search comes first.
  - **Q-78: "yes ok".** A start-up task is gated on instruction counts (`perf stat -e instructions:u` of `--version` and of
    `start_literal`), with the usual no-regression rule on the eligible cases. The planning session of item 1 writes the exact reading
    (how many runs, what counts as a gain) into its task.
  - **Q-76 and Q-77: "need further explanation".** Not answered. The session explained them to the user and rewrote both questions
    (below); while they are open, the step of items 3 and 4 can be planned up to the statement of item 3a's theorem and no further.
    Items 1, 2, 4, 5 and 6 do not depend on them.
  - Statuses: Q-74, Q-75 and Q-78 answered here and off the list. PR-62 "accepted for planning (A-59): items 1 to 6 and item 8's probe;
    Q-76 and Q-77 open". Nothing is planned yet: PLAN.md has no task of the round. Open questions: Q-19, Q-42, Q-43, Q-76 and Q-77;
    numbering continues from Q-79.
- **A-60 (Q-77; PR-62; PR-25; 2026-12-01, the user, session 453, after the explanation of Q-76 and Q-77).** The user: "on Q-77, yes,
  it may be weakened if the performance gets improved with this change."
  - **The answer.** PR-25's obligation (c), the cache at the stop equal to the per-line loop's, may be weakened to "the cache it leaves
    is a valid one", **on a condition: the design that needs the weakening is faster**. The session reads the condition as Phase 18's
    rule 4 read it (its reading, not the user's words): a design that keeps the exact cache is tried or estimated first, and the
    weakened obligation is used only where a prototype of the design that needs it shows a gain the exact one does not reach. Without
    such a measurement PR-25's obligation stands as accepted (A-35).
  - **What it brings with it**, as Q-77 said and the user accepted with the answer: for such a design "same output" is "correct lines"
    by the specification and tests, not a theorem of equality; and the closing theorems of the matcher are restated over the property
    of the tables (`Cache.Ok` and its companions) where they now say `RegexMatcher.CacheOf`. That restatement is a change of fixed
    statements (Phase 13 rule 1), allowed by this answer for that purpose only, and written out in the planning session of the step
    that uses it.
  - **What it does not change.** PR-62's items 1 to 6 as proposed: item 4 keeps the caches of the present loop, so the weakening is
    not used there. Q-76 (equality or specification for item 3a's read-only entry) is not answered by this.
  - Statuses: Q-77 answered here and off the list. PR-25 "accepted in principle (A-35); obligation (c) may be weakened where it is
    measured to gain (A-60); not planned". Open questions: Q-19, Q-42, Q-43 and Q-76; numbering continues from Q-79.
- **A-61 (PR-62; A-59; PLAN.md Phase 21; 2026-12-01, the user, session 453, after A-60).** The user: "ok so lets plan the performance
  round properly now."
  - **What the session did with it.** It wrote PLAN.md "Phase 21: performance, round three": the rules, the first step in exact
    text (P21.1, P21.2, P21.3), and the later steps as briefs. The session's reading (its own, from A-59's "each step is planned in a
    session of its own, with exact text, before any implementation", which this answer does not withdraw): "properly" means the
    step that can be planned now is planned to the standard of Phase 19 (each task one printed patch, built, proved, run through
    the four commands and timed in a scratch worktree before it was printed), and the steps that cannot be yet (step 2 waits for
    Q-76; steps 3 and 4 have counts and no prototype) get a brief that says what their planning session does first, not tasks
    written from estimates.
  - **Decided in the planning, for the user to overrule**: the tasks commit on the branch of the checkout they run in, one commit a
    task, no worktree of their own (the patches are small and each is undone with `git apply -R`; Phase 19's model, not Phase 18's
    rule 5). P21.1's gate is A-59's instruction reading with fixed thresholds (below half on two commands, not above on the third),
    and the time schedule for regressions only. P21.2's targets are the six `-n` searches of the tree.
  - Statuses: PR-62 "accepted for planning (A-59): items 1 and 2 planned as PLAN.md P21.1 to P21.3 (A-61); items 3 to 6, 8 and 9
    are briefs of Phase 21; Q-76 open". Open questions: Q-19, Q-42, Q-43 and Q-76; numbering continues from Q-79.
- **A-62 (Q-76; PR-62 item 3a; PLAN.md Phase 21, step 2; 2026-12-01, the user, session 453, after the plan of Phase 21).** The user:
  "on Q-76 - lets try the equality route."
  - **The answer.** Option A of Q-76: the read-only entry into the lazy DFA is to be proved **equal** to the present search
    (`findFwdImp`) on the same cache: the same result whenever the new path answers, with the cache's counters (`bytesSearched`,
    `progress`) brought to the same values, so that the matcher stays the function the seventeen `primary-spec` theorems are about.
  - **"Try"**, as the session reads it (its reading; the question's recommendation said the same): the planning session of step 2
    first probes the induction over `fwdLoop` and `fwdAfter` (a run-first check of the statement with the cache compared, then the
    proof of one step of the loop). If the probe shows the induction does not go through, the specification route (option B) is the
    fallback, and it goes back to the user as a proposal before it is planned: B changes what is proved ("still correct", not
    "nothing changed") and needs the searcher lemma Q-76 named.
  - Statuses: Q-76 answered here and off the list. PR-62 item 3a: "equality with `findFwdImp` (A-62)". Step 2 of Phase 21 no longer
    waits for an answer; it waits for its planning session. Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-79.
- **A-63 (PLAN.md P21.2, Phase 21 rules 4 to 6; Phase 18 rule 4; 2026-12-01, the user, session 453).** The session reported that
  P21.2's estimate puts its targets at 8 to 11%, at rule 4's bar of 8% with unrelated cases moving as much under load, so that a
  proved change could be undone by its own gate, and asked whether the rule should be kept for this task. The user: "no we may
  ignore this rule for that task".
  - **The answer.** For P21.2, Phase 18's rule 4 (a gain strictly over 8% on a named target, or the task is dropped) does not
    apply. The session's reading of what stays (its own): rule 3 does, so the task's schedule is still run and read for eligible
    regressions, and the numbers of the six `-n` tree cases are recorded whatever they are; rule 1 does (the proof ships with the
    patch). The waiver is for P21.2 only: later tasks of Phase 21 are gated as their planning sessions write, by Phase 18's rules
    unless the user says otherwise then.
  - **What the session changed with it, for the user to overrule**: with no gain to show, P21.2's schedule has the standing of
    P21.1's (regressions only), so rule 6 treats both alike: over the cap, the task is done on its other lines and P21.3's table
    is its regression check. No task of step 1 can now wait on the machine's load except P21.3.
  - Statuses: no proposal. Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-79.
- **A-64 (PLAN.md Phase 21, step 2; PR-62 items 3 and 4; 2026-12-01, the user, session 457).** The user: "This is a
  planning only session. I want you to check the current benchmarks we have and Step 2 of the PLAN.md. the goal is to
  optimize this implementation as much as we can, possibly surpassing ripgrep's performance."
  - **What the session did with it** (its reading, for the user to overrule). This is the planning session Phase 21's
    step 2 waits for (A-59: each step is planned in a session of its own, with exact text, before it is built), so the
    line "a session that finds P21.1 to P21.3 `[x]` stops" does not bind it. "Planning only": no port file, test or
    script changed on `main`; the prototypes and the probe ran in a scratch worktree. The session did the brief's four
    "First" items (the run-first check of item 3a's statement with the whole cache compared, the proof probe, the
    prototype of items 3a, 3b and 4 on the real searcher and `SummarySink`, the `-c e` prototype), measured every case
    in instructions, and wrote PR-63. It wrote no task: the measurements put a design choice to the user (Q-79), and
    the one piece both answers keep (the read-only search) must change shape first (PR-63, finding 4).
  - **"Check the current benchmarks"**: the current table is session 456's (P21.3: binary `506c0a59`, 2.97 times rg on
    the geometric mean of the 54 cases, 2.73 on the first 47). The files `bench.txt` and `bench-ctl.txt` at the root of
    the checkout (untracked) are from 2026-11-25, binary `43538b2d` (before Phases 19 to 21): stale, not read.
  - Statuses: PR-63 proposed. Open questions: Q-19, Q-42, Q-43 and Q-79; numbering continues from Q-80.
- **A-65 (Q-79; PR-63; PR-25; PLAN.md Phase 21, step 2; 2026-12-01, the user, session 457, after PR-63).** The user: "ok lets
  try B on Q-79".
  - **The answer.** Option B of Q-79: step 2 is the batched round. The round holds the matcher's cache across lines and writes
    the lazy DFA's counters once at its end, so the cache at each stop is exactly the one the per-line loop leaves (A-62's
    equality kept; A-60's weakening not used), through PR-25's `scanCandidateLines` (a new `Matcher` method with a default
    body); and the summary sink's count mode is handed n matched lines at once, which brings part of step 4 (PR-62 item 6)
    into step 2. Both are `Api` changes, which this answer allows for this purpose (CLAUDE.md rule 4): the planning session
    prints them before anything is built.
  - **The session's readings** (its own, for the user to overrule). (1) The sink's batch is a new `Sink` method with a default
    body (the n calls of `matched`), as Q-79 said the session would take, not a round in `Core/Search.lean` that names
    `SummarySink`: the user did not pick the other. (2) "Try", as A-62 read it: the planning sessions of step 2 probe first
    (the undecided calls counted on the six regressing cases, the read-only loop in its resuming shape with its equality, the
    fold's theorem against `findByLineFast`'s loop, the sink's law). If a probe shows B does not hold (a theorem that does not go
    through, or a prototype whose gain is not above A's), it comes back to the user as a proposal; option A is not planned
    without one. (3) Not a promise of parity: PR-63's ceilings for B are 2.3 to 4 times rg.
  - Statuses: Q-79 answered here and off the list. PR-63 "accepted, option B (A-65)". PR-25 "accepted in principle (A-35); its
    batched scan is step 2 of Phase 21 (A-65); obligation (c) kept exactly there". Open questions: Q-19, Q-42 and Q-43; numbering
    continues from Q-80.
- **A-66 (A-65; PR-63; PLAN.md Phase 21, step 2; 2026-12-01, the user, session 458).** The user: "This is a planning-only
  session: plan Phase 21's step 2 as option B (DECISIONS.md A-65, the batched round). [...] Do the six probes the 'Decided
  (A-65)' bullet lists, in that order, in a scratch worktree [...]. Also measure the per-line plumbing that B leaves (the
  window Input, the read-only loop's Scan and FwdRO records, isImpossible and getPrefilter per line) and fold its removal into
  the step. Prefer instruction counts to wall times if the load is above 2. If a probe shows B does not hold, stop and write
  it up as a proposal for me (A-65's 'try'). Otherwise write step 2's tasks into PLAN.md in exact, compiled text, including
  the two Api changes [...]. If that doesn't fit in one session, finish a coherent part, split the rest per CLAUDE.md rule 7,
  and log it. Commit documents only."
  - **What the session did with it** (its reading, for the user to overrule). The six probes ran in order in two scratch
    worktrees (PLAN.md Phase 21, "Step 2: the batched round", lists what each found). No probe showed that B does not hold:
    the prototype of the whole is 0.36 of session 457's per-line prototype on `one_every_line` and 0.27 to 0.85 of it on the
    other targets, in instructions, and its two regressions are of its code (a cache shared at one call; a line end found
    twice), so no proposal was written. One probe changed the design: A-65's `Sink` method as decided is exact only with a
    second method, `mayQuit` (Q-80). "Exact, compiled text" did not fit: P21.4 (the read-only search with its resume, proved)
    and the two `Api` changes are printed and were compiled; P21.5 to P21.9 have their content and "done when" lines and no
    status marker, for step 2's second planning session (CLAUDE.md rule 7). The per-line plumbing was measured (a ceiling's
    profile and allocations, then the prototype's) and its removal is in P21.5 and P21.7: one `Input` a fold, proved
    (`fwdLoopRO_input`), `isImpossible` and the prefilter read once a fold, lines found without `Lines.locate`.
  - **Decided in the planning, for the user to overrule**: step 2's tasks commit on the branch of the checkout (rule 7 of
    Phase 21), not on a branch of their own; P21.4 to P21.8 are not timed and P21.9 times the whole step against the binary
    before P21.4, undoing the step's patches if it fails. A new branch would need the user (D-019); undoing by `git apply -R`
    is Phase 19's and step 1's model.
  - Statuses: PR-63 "accepted, option B (A-65); planned in part, A-66". Open questions: Q-19, Q-42, Q-43 and Q-80; numbering
    continues from Q-81.
- **A-67 (Q-80; A-65; PLAN.md Phase 21, step 2, P21.6; PR-25 obligation (c); 2026-12-02, the user, session 459, after P21.4).**
  The user: "lets do option A for Q-80".
  - **The answer.** Option A of Q-80: the sink's batch is A-65's method and a second one. `matchedRun` as decided (by default
    the n calls of `matched`, stopping at the first `false`), and `mayQuit : S → Searcher → Bool`, default `true`, "whether
    `matched` may answer `false`". The round batches only for a sink that answers `false` there (the summary sink counting,
    without `-l` or `-q`), and hands every other sink each line before it searches for the next, so the matcher's cache at a
    stop is the per-line loop's (obligation (c) kept exactly, as A-65 decided; A-60's weakening not used). Three `Api`
    additions, not two: `Matcher.scanCandidateLines`, `Sink.matchedRun` and `Sink.mayQuit`, as PLAN.md's `P21-api` block
    prints them. This answer allows the third for this purpose (CLAUDE.md rule 4); a change to the printed text is still a
    redesign.
  - **The session's readings** (its own, for the user to overrule). (1) An answer, not a planning session: nothing was
    built or planned here. P21.5 to P21.9 keep no status marker until step 2's next planning session prints them, and that
    session's list (the end of PLAN.md "Step 2: the batched round") now starts at its second item. (2) Options B (one query
    method) and C (exactness weakened for a sink that may stop) are not taken; B's possible gain on `-c e` (one call a buffer
    instead of one a run) stays unmeasured.
  - Statuses: Q-80 answered here and off the list. No proposal's status changes (PR-63 "planned in part, A-66"; PR-25 "(c)
    kept exactly, A-65"). Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-81.
- **A-68 (A-65; A-66; A-67; PR-63; PR-25; Q-81; PLAN.md Phase 21, step 2; 2026-12-02, the user, session 460).** The user:
  "This is a planning-only session: finish planning Phase 21's step 2 (option B, A-65). [...] Do the list at the end of the
  step 2 section in its order. First, find and remove the shared matcher cache at the prototype's call into `round` (it makes
  one_words_1k 2.17 times base); look in the generated C of the specialisation the binary runs, and confirm the fix with
  dbgTraceIfShared and instruction counts on one_words_1k and ctl_words_100_w. Prefer instruction counts to wall times if the
  load is above 2; time a schedule only if the load allows. Then write P21.5 to P21.9 into PLAN.md in exact, compiled text, as
  P21.4 is written: each task one printed patch with its proof, built and run through the four commands in the scratch
  worktree before it is printed, and the printed patch extracted back from PLAN.md and checked with git apply --check against
  main. If a probe shows B does not hold, stop and write it up as a proposal for me. If it doesn't fit in one session, finish
  a coherent part, split the rest per CLAUDE.md rule 7, and log it. Commit documents only."
  - **What the session did with it** (its reading, for the user to overrule). The list ran in its order (PLAN.md "What
    session 460 found", findings 8 to 17). The shared cache was found in the generated C (a closure of 17 parameters, which
    `lean_apply_1` cannot hand its captured values without a retain) and removed, confirmed both ways as asked. **No probe
    showed that B does not hold, so no proposal was written**: in instructions the whole step is 0.185 of the binary before
    it on `one_every_line`, 0.211 on `ctl_short_lines`, 0.252 on `one_count_invert_dense`, 0.380 on `one_count_dense`, 0.921
    on the geometric mean of the 54 cases, every output equal. Two printed statements were false and both were kept by
    repairing the port, not weakened: P21.5's for session 458's prototype text (a `step` that goes back), and the round's
    for NUL as the line terminator. No time schedule ran (the load).
    **P21.5, P21.6, P21.7 and P21.9 are printed in exact text**: the first three each a patch with its proof, run through
    the four commands and extracted back from PLAN.md; P21.9 is the gate and has no patch. P21.8 is a brief (below).
  - **Decided in the planning, for the user to overrule** (PLAN.md has each where it applies):
    1. **The round is batch-only.** It runs only for a sink whose `mayQuit` answers `false`; every other sink runs the loop
       as it is today (renamed `matchByLineFastLoop`). Session 458's prototype also ran a one-line mode of the round for
       the other sinks, which cost 4% on `-o`; it is gone. A-67's sentence for those sinks ("hands every other sink each
       line before it searches for the next") is what the loop does, so this is read as inside A-67.
    2. **No round with NUL as the line terminator** (`--null-data` keeps the loop): there the round's equality with the loop
       is false for a matcher that answers an offset beyond the buffer, and the theorem is about every matcher.
    3. **The sink's laws** are one structure with an invariant (`Sink.TakesRuns`), proved for the summary sink (for a
       matcher that cannot fail, which `RegexMatcher` is) and for `DrainSink` over a sink that keeps them. That the worker's
       printer holds no output when a round begins is a hypothesis of the theorem about the worker's sink, not proved.
    4. **P21.8 (what a line still allocates) is not part of the step's gate**: the session measured 5.0 allocations a line
       left and prototyped no removal, so P21.8 is a brief after P21.9 for a planning session of its own, and P21.9 times
       the tree P21.7 leaves. Rule 1 of step 2 is reworded for it (P21.4 to P21.7 not timed; undo from P21.7).
    5. **Two cases rise in instructions and are not tuned**: `ctl_long_lines` 1.100 and `one_only_matching_count` 1.043, both
       under 15 ms, so under the 30 ms floor of Phase 18 rule 3 and not eligible regressions. P21.9's table will show their
       times.
    6. **Session 459's open item** (a check of `hybrid-fwd-ro` that passes on nothing recorded) is settled in P21.7's patch.
    7. **P18.3b** (A-42: "let it ride with PR-25"): this step takes its two targets, so where it goes is a question for
       the user, Q-81. Its "Depends on" in PLAN.md says so; it stays skipped.
  - Statuses: PR-63 "accepted, option B (A-65); planned, A-66 and A-68"; PR-25 "planned as PLAN.md P21.4 to P21.9". Open
    questions: Q-19, Q-42, Q-43 and Q-81; numbering continues from Q-82.
- **A-69 (A-68; PR-62; PR-63; PLAN.md Phase 21, step 2, P21.8; 2026-12-02, the user, session 465).** The user: "This is a
  planning session, and I'm asking for it: plan what is left of Phase 21 step 2, "a line without allocation". The live brief
  is PLAN.md "P21.8 What is left of a line". It overrides Phase 21's rule that a session finding P21.1–P21.9 [x] stops.
  [...] Do P21.8's three "does first" items in order. Baseline: `.lake/p21/P21.9/B` (sha256 starts `2986edfbf6879925`).
  (1) Count the allocations a line again on that binary. [...] (2) Prototype each removal on its own, in a scratch worktree,
  never on main, and measure it in instructions on `one_every_line`, `ctl_short_lines` and `one_count_dense`. (3) Say what
  each removal costs in proof. The statements of P21.5's and P21.7's theorems must stay as they are (`coreLines`,
  `runStep`, `Core.matchByLineFast_eq`). P21.7's proof file ties three copies of port text to the port by `rfl` (finding
  17c). No `Api` change without me: write a proposal in DECISIONS.md part 3. The gate: `ctl_short_lines` now runs at 12.4
  ms, under the 30 ms floor, so it can only be read in instructions. Choose the time targets from cases that are still
  eligible (A median ≥ 30 ms). If no removal clears the 8% bar, bring that to me as a question. Do not waive the gain
  yourself (A-63 was my call, for P21.2 only). Two possible endings, either is fine: (a) Tasks with markers, in exact
  text, each patch built, proved and run through the four commands on a scratch tree, then extracted from PLAN.md and
  checked with `git apply --check`, with checkable "done when" lines. (b) The brief dropped, with its numbers recorded. A
  probe that fails becomes a proposal, not a plan. [...] Record this request as the next A-entry in DECISIONS.md."
  - **What the session did with it** (its reading, for the user to overrule). The three items ran in their order in a
    scratch worktree of `a43ea61` with the collaborator's rename in `RabinKarp.lean` (whose base binary hashes
    `2986edfbf6879925`); nothing under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `scripts/` or `c/` changed on `main`.
    (1) Finding 14 holds in number and is corrected in what it names: on `ctl_short_lines` the loop allocates 5 objects a
    line, the step's pair (24 bytes) and its `some` (16 bytes) in `coreLines`, `memchr`'s `some`, `FwdRO.done` and `Scan`;
    the run record is updated in place. (2) Six removals were prototyped alone and in stacks (PLAN.md "What session 465
    found"; PROGRESS.md "Session 465" has the tables). (3) Each one's proof cost is written there. **One task is printed,
    P21.10** (A and R below together: the step's pair and its `some` gone, the run record updated in place; 0.855 of the
    instructions on `one_every_line`, 0.875 on `ctl_short_lines`, 0.944 on `one_count_dense`), built, proved (the
    statements unchanged) and run through the four commands on the scratch tree, then extracted from PLAN.md and checked
    with `git apply --check`. Its gate is time, with `one_every_line` the named target; one schedule of it, run by the planning
    session on the same binaries, named `one_every_line` an eligible gain (−11.78% on the medians) and no eligible
    regression. **The rest is a proposal, PR-64,
    with Q-82**: the one removal near the bar on top of P21.10 (D, `FwdRO` packed in a word: 0.863 to 0.927 of its time
    on `one_every_line` in four quick timings) also raises `one_words_1k`, an eligible case, by 5.8% in instructions, and
    its proof was not written. No `Api` changes.
  - **Decided in the planning, for the user to overrule** (PLAN.md has each where it applies):
    1. **A and R are one task.** A alone (the step called at one place in `coreLines`) is 0.933 of the instructions on
       `one_every_line`, but the run record is then rebuilt a line (64 bytes); R alone (`runStep`'s four record updates out
       of line) is 1.023 there and 0.944 on `one_count_dense`. Together: 0.855 and 0.944, 3 allocations a line.
    2. **P21.10's gain target is `one_every_line` alone** (63.0 ms in P21.9's table; the prototype 0.841 to 0.926 of the
       base in eight quick timings, one of them above the bar, and 0.855 in instructions). `one_count_dense` and `one_count_invert_dense` fall 5.6% and 4.0% in instructions,
       under the bar, so they are not named; `ctl_short_lines` is read in instructions only, in the "done when" line.
    3. **B is dropped**: the line end found eight bytes a step in Lean in place of `memchr` is 0.976 of the instructions
       on `one_every_line` but slower in time on both `Pre` cases (1.06 to 1.08). **B-C is not proposed**: the same with
       a C function that returns no `Option` is new C (rule 9 as A-59 amended it) and showed no time gain.
  - Statuses: PR-64 open, with Q-82. Open questions: Q-19, Q-42, Q-43, Q-81 and Q-82; numbering continues from Q-83.
- **A-70 (Q-82; PR-64; A-69; PLAN.md Phase 21, step 2; 2026-12-02, the user, session 465, after the planning).** The user,
  on Q-82: "if the performance improvement is too little and it also raises another case I don't think D is worth it".
  - **Decided:** option B. D (`FwdRO.done` packed in a word) is not planned: its gain on `one_every_line` is near the bar
    and it raises `one_words_1k`. C, which did not clear the bar even on top of D, and B and B-C (PR-64 items 4 and 5)
    are not planned either. Step 2 ends with P21.10; PR-64 stays as the record of what a line still allocates after it.
  - Statuses: Q-82 answered here and off the list. PR-64 "closed, option B (A-70): not planned, kept as the record".
    Open questions: Q-19, Q-42, Q-43 and Q-81; numbering continues from Q-83.
- **A-71 (PLAN.md Phase 20 rule 2; A-54; 2026-12-03, the user, session 467).** The user ruled that a primary spec is
  the theorem that proves a definition correct, one a definition: when two theorems are needed, a new theorem that is
  their union is the definition's primary spec. They asked for the unions to be written and the primary specs marked.
  - **The rule applied.** A definition's primary spec states that its output is right against an independent
    description. Equalities to older code (`_eq`), invariants used inside other proofs, and corollaries (`_none_spec`
    after `_some_iff`) are not primary specs, and neither is a theorem that only uses the definition to state
    something about another one. A union holds what the repo's own specs already bundle (the output's well-formedness,
    as `stripFromMatchAscii_spec` and `compile_spec` do), not the syntactic `HirBytes` facts or the NFA shape facts
    (`compile_size`, ...). A one-directional statement counts where the definition over-approximates on purpose
    (`isImpossible`, `nonMatchingBytes`, prefilters, literal extraction).
  - **Decided: 71 markers** (`/usr/bin/grep -rn '^/-- primary-spec (' LeangrepProofs | wc -l`). Ten of the seventeen
    keep theirs (`matchEndsB_iff`, `props_sound`, `RegexInfo.isImpossible_spec`, `Compiler.compile_spec`,
    `PikeVM.search_spec`, `DFA.trySearchFwd_spec`, `nonMatchingBytes_spec`, `stripFromMatchAscii_spec`,
    `RegexMatcherBuilder.buildMany_built`, `Extractor.extractUntagged_sound`). The other seven become parts of four
    unions that carry the marker, with their Phase 20 block: `Regex.searchHalfWith_isMatchWith_spec` (closing),
    `prefixes_spec` (A4), `ConfiguredHIR.new_spec` (A3, with `ConfiguredHIR.new_wf`) and `RegexMatcher.matcher_spec`
    (closing, with `RegexMatcher.scanCandidateLines_eq`). Eleven more unions: `Literal.Extractor.extract_spec`,
    `toArray_accepts_ordered`, `IntervalSet.new_spec`, `push_spec`, `canonicalize_spec`, `union_spec`,
    `intersect_spec`, `difference_spec` and `negate_spec`, `Core.locate_zeroWidth_spec` and `MatchStrategy.new_spec`.
    46 existing theorems are newly marked, with the crate as the block (`memchr`, `aho-corasick`, `regex-syntax`,
    `regex-automata`, `grep-regex`, `grep-searcher`, `globset`, `ignore`). Each marker's sentence says only what is
    proved, and names what is not covered where the theorem is partial.
  - **What changes in the code.** Proof modules only: the fifteen unions (each proved by the anonymous constructor of
    its parts) and their axiom guards, a guard for `eqb_matches_all`, which had none, and doc comments. A doc comment
    of its own keeps its text after the marker line. The seven parts keep their statements and proofs; their doc
    comments now say "Part of `<union>` (A-71)". No theorem is deleted or weakened; the port does not change.
  - **Consequences.** Phase 20 rule 2's count is now 71 (the rule carries a note). The printed blocks of the closed
    tasks that hold the seven parts' doc comments (P20.9, P20.11, P20.19, P20.20, P20.20a) no longer match the module
    text on those doc lines, so `verify-printed.py` reports them; their "done when" lines are left as they were. The
    theorems are added outside a Phase 13 task, at the user's request.
  - **Left to the user.** Whether the `HirBytes` facts join the unions. probe-lean (0.25.0) attaches a marked theorem
    to every definition its statement names, so it still reports 35 definitions that two marked theorems name (20 of
    them have no correctness theorem of their own), and its name-order tie-break gives three definitions the wrong
    theorem: `RabinKarp.new` gets `prefixIds_spec`, `GlobSet.matchesCandidate` gets `Gitignore.matchedStripped_lastRule`
    and `Extractor.extractUntagged` gets `InnerLiterals.oneRegex_spec`. A marker that names its definitions would be a
    probe-lean change.
  - Statuses: open questions unchanged (Q-19, Q-42, Q-43 and Q-81).
- **A-72 (PR-62 item 5; PLAN.md Phase 21, step 3; 2026-12-03, the user, session 468).** The user: "This is a planning
  only session. I want you to check the current benchmarks we have and Step 3 of the PLAN.md. the goal is to optimize this
  implementation as much as we can, possibly surpassing ripgrep's performance."
  - **What the session did with it** (its reading, for the user to overrule). It took the request as step 3's planning
    session, on A-64's and A-69's pattern: no file under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `scripts/` or `c/`
    changed on `main`; the prototypes ran in a scratch worktree of `7e4c9cc` with the collaborator's rename in
    `RabinKarp.lean` applied (base binary `cbeb2850e8379b71`, P21.10's B). "As much as we can" was read as: every cost of
    the iterator measured and prototyped, but a task printed only where it needs no `Api` change, is proved, and shows
    the 8% gain on an eligible case in a planning schedule (Phase 18 rule 4; the bar was not waived). "Surpassing rg" was
    read as the direction, not a gate: PR-65 says how far each piece takes the cases and what is left.
  - **The benchmarks.** The current table is session 466's (P21.10, binary `cbeb2850`): 2.71 times rg on the geometric
    mean of the 54 cases, 2.60 on the first 47, no case at rg. The untracked `BENCHMARK.md` is one step behind (2.74,
    P21.9's binary); `bench.txt` and `bench-ctl.txt` are from 2026-11-25. None was changed.
  - **Found** (PLAN.md "What session 468 found", findings 22 to 26; PR-65): the iterator copies the buffer from its
    start for every matched line (6.34 GB on `one_count_matches_dense`); a match costs 4,019 instructions on the `Pre`
    path and 15,748 on the lazy DFA's (rg 319 and 1,298). Four prototypes; R and W together take
    `one_count_matches_dense` to 0.436 of its instructions (327 to 122 ms; rg 29).
  - **Printed: P21.11** (the iteration as a pure fold, the copy kept, no `Api` change; 0.856 of the instructions on
    `one_count_matches_dense`), built, proved (`foldIterGo_eq`, `foldIterAtInContext_eq`; P21.6's statements unchanged; its
    run-first check a suite of `Tests/PrinterUtil.lean`) and run through the four commands on the scratch tree, then extracted from PLAN.md and checked with `git apply
    --check`. One schedule of its gate, run by the session on the same two binaries, named `one_count_matches_dense`
    an eligible gain (328.0 to 275.0 ms on the medians, −16.16%) and no eligible regression; 0.988 of before on the
    geometric mean of the 54 cases, 2.69 times rg.
  - **Proposed: PR-65, with Q-83 and Q-84**: the copy's removal and the direct searches need a `Matcher` method (an `Api`
    change); the removal on the lazy DFA's path is not exact for its cache.
  - Statuses: PR-65 open, with Q-83 and Q-84. Open questions: Q-19, Q-42, Q-43, Q-81, Q-83 and Q-84; numbering continues
    from Q-85.
- **A-73 (Q-83; Q-84; PR-65; PR-21 candidate 3; A-42; PLAN.md Phase 21, step 3; 2026-12-03, the user, session 468, after the
  planning).** The user asked why Q-84 recommended C rather than A. The session answered that Q-84 had left out A-42, which
  accepted PR-21's candidate 3 ("the end bound in `Input`") "together with the search-entry work", that its "266 places"
  was not a checked count, and that A removes the copy for every pattern where W did so only for a regex with no
  look-around; and it recommended A, built together with the engine's per-match work rather than on its own now. The user:
  "ok lets go with both recommendations in this case for Q-83 (yes) and Q-84 (A)".
  - **Decided: Q-83 A.** The class `Matcher` gains a method for a line's matches up to an end (`foldMatchesTo`, with
    `findAtTo`, as PR-65 item 3's prototype R named them), whose default body is P21.11's fold on the copy; `RegexMatcher`
    overrides it: the `Pre` strategy on the buffer with the line's end as the span's end (exact, through a locality lemma
    for `Choice.find`), every other strategy by `searchWith` on the copy, one `Input` a match. Each override is proved
    equal to the default, the cache included (A-62). An `Api` change, allowed here; the planning session prints it before
    anything is built.
  - **Decided: Q-84 A.** An end of the haystack in `Input` (the twin of `haystackStart`), honoured by every engine, so
    that a search ends at a line's end without a copy and reads the end of input there: exact for every pattern,
    look-around included, and on every path (the lazy DFA's, the PikeVM's, the replacer's). It confirms A-42's acceptance
    of PR-21's candidate 3. As recommended, it is planned together with the engine's per-match work (PR-65 item 5;
    PR-22's candidate 2, accepted in A-42), not before it, so that the search loops both change are proved once.
  - **The session's reading, for the user to overrule** (PLAN.md has each where it applies): step 3's next planning
    session plans both, Q-83's method first (its default body is P21.11's fold, so its tasks need P21.11 `[x]`); it
    decides whether the end of `Input` with the engine's per-match work stays in step 3 or becomes a step of its own, and
    whether Q-83's locality lemma for `Pre` is still needed once `Input` has an end. PR-21's candidate 3 leaves step 4's
    brief, which keeps candidate 4.
  - **Corrections to Q-84 as written** (its text is this file at commit `66d6ef5`): it did not cite A-42; "`Input` is in 266
    places" is not a checked count: `haystackStart`, the field A would twin, appears 327 times in 26 files, 11 of them
    proof files, and the proofs under `LeangrepProofs/RegexAutomata` state facts about `haystack.size` 119 times in 8
    files (the PikeVM's, the lazy DFA's, the read-only search's, determinization's, `meta`'s). And A is not only the lazy
    DFA's piece: it also removes the copy on `one_dense_captures` (`(f)n\b`), where `memcpy` is about 17% of the samples.
  - Statuses: Q-83 and Q-84 answered here and off the list. PR-65 "accepted, Q-83 A and Q-84 A (A-73)". Open questions:
    Q-19, Q-42, Q-43 and Q-81; numbering continues from Q-85.
- **A-74 (A-73; PR-65; PR-66; PLAN.md Phase 21, step 3; 2026-12-03, the user, session 470).** The user: "This is a planning
  only session. I want you to check the current benchmarks we have and the second part of Step 3 of the PLAN.md. the goal
  is to optimize this implementation as much as we can, possibly surpassing ripgrep's performance."
  - **What the session did with it** (its reading, for the user to overrule). It took "the second part of step 3" as
    A-73's two decisions and step 3's next planning session, items (a) to (c) of its brief, on A-72's pattern: no file
    under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `scripts/` or `c/` changed on `main`; the work ran in a scratch
    worktree of `f27a2c9` with the collaborator's rename in `RabinKarp.lean` applied (base binary `a4d87454c94b765b`,
    P21.11's B). "Surpassing rg" was read as the direction, not a gate.
  - **The benchmarks.** The current table is session 469's (P21.11's gate, binary `a4d87454`): 2.71 times rg on the
    geometric mean of the 54 cases, 2.61 on the first 47, no case at rg. The untracked `BENCHMARK.md` (2.74, P21.9's
    binary) is two tasks behind; `bench.txt` and `bench-ctl.txt` are from 2026-11-25. None was changed or re-timed.
  - **Printed: P21.12** (A-73's (1), Q-83 A): the `Matcher` method `foldMatchesTo`, its default body P21.11's fold on
    the copy, and `RegexMatcher`'s override for the `Pre` strategy, proved equal to the default with no hypothesis, the
    cache included (`RegexMatcher.foldMatchesTo_eq`), and put together with the printer's equality
    (`RegexMatcher.foldMatchesInContext_eq`). 0.555 of P21.11's instructions on `one_count_matches_dense`.
  - **Narrower than A-73 says, on purpose** (each with its number): (i) the `Core` strategy keeps the default body, where
    A-73 has "every other strategy by `searchWith` on the copy, one `Input` a match": prototype R's version of it was
    worth about 2% of P21.11's instructions on `one_only_matching_dense` (0.931 against F's 0.947 over the base), and the
    copy and the engine's cost there are A-73's (2); (ii) the window (no copy) covers four of the seven prefilters
    (`memchr`, `memchr2`, `memchr3`, a byte set), whose locality is proved without a hypothesis; memmem, Rabin-Karp and
    Aho-Corasick are called directly on the copy (exact, no locality needed): `ml_dense_4m` (memmem, `x\n`) 0.887 of
    P21.11 against prototype R's 0.858. Their locality is PR-66's.
  - **A-73's (2), the end of `Input` with the engine's per-match work: its own step** (A-73 left the call to this
    session). Surveyed, not prototyped: PR-66.
  - **Proposed: Q-85** (whether `foldMatchesTo_eq` joins A-71's union `RegexMatcher.matcher_spec`).
  - Statuses: PR-66 open. Open questions: Q-19, Q-42, Q-43, Q-81 and Q-85; numbering continues from Q-86.
- **A-75 (PR-62 item 6; PR-21 candidates 2 and 4; A-42; PR-66; Q-81; Q-85; PLAN.md Phase 21, step 4; 2026-12-03, the user,
  session 472).** The user: "This is a planning only session. I want you to check the current benchmarks we have and the
  second part of Step 4 of the PLAN.md. the goal is to optimize this implementation as much as we can, possibly surpassing
  ripgrep's performance." Step 4 had only a brief, so the session asked what to plan; the user answered eight questions:
  - **Scope: "Both, step 4 first".** Step 4 (the printing sinks) is planned first; PR-66 (step 3's second part, the end of
    `Input` and the engine's cost a match) after it, as far as the session reaches (its item (a), the prototype, first).
  - **Design: "Batched printing".** Step 4's main item is not PR-21 candidate 4 alone (a direct path for one printed line)
    but step 2's batched round for the standard printer: `StandardSink` overrides `matchedRun` and `mayQuit`, and the
    round (`roundKind`) takes searches with line numbers, a run's first line number counted by the round. A run of n
    printed lines is one sink event. Measured before the question (binary `ae34b5cc`, `one.txt`, 797,435 lines, `-a`):
    `-v zzzzqqqq` 3.96 G instructions:u against rg's 0.37 G (about 4,970 a printed line against 470), `-n -v` 5.06 G
    against 0.77 G; the flat profile of `-v`: allocation and freeing about 45%, `StandardSink.matched` 13%, the invert
    loop 9%, the stdout `IO.Ref` copy (PR-21 candidate 1) about 5%. `StandardSink` keeps the class's defaults today
    (`mayQuit` true, no `matchedRun`), so the round never runs for it, and `roundKind` refuses line numbers.
  - **JSON: "Standard first, JSON later task".** The JSON sink's `matchedRun` (with a profile of its encoder) is a later
    task of the same step, after the standard sink's; JSON `-v` is 15.3 G instructions against rg's 7.3 G.
  - **A drain once a run: "Accept for runs".** `DrainSink` takes and writes once a run event, not once a line. This amends
    A-42's "no" to PR-21 candidate 2 for that case only: the output of a successful run is the same bytes; on a terminal the
    lines of one run appear together; on a failed write (a full disk) the bytes written before the error may differ from
    rg's. Draining across events or across searches stays rejected (A-42). The difftest cases of `/dev/full` and of a
    broken pipe must still pass. (Read by the session, for the user to overrule: a matcher error part way through a run
    loses the run's lines that the per-line path would have written, the other half of candidate 2's objection, and the
    question did not put it; so the standard sink answers `mayQuit` false only for a configuration whose run needs no
    matcher call: no match granularity, no replacement. A wider round is a new question.)
  - **Q-81: "B: re-plan for the loop's searches".** P18.3b is not closed: a later planning session measures the loop's
    cost on the searches that keep it (context, `-m`, `--passthru`, the configurations that need match positions) and
    prints P18.3b again if it clears rule 4's bar. Its printed text stays stale until then and is not a task to take.
  - **Q-85: "A: add it".** `RegexMatcher.foldMatchesTo_eq` joins A-71's union `RegexMatcher.matcher_spec` as a fourth part,
    by a task; step 4's standard-sink override, if it brings a theorem of the same kind, joins the same way.
  - **The session's plan: "Print P21.13 + P21.14".** The two tasks of the standard sink written with their proofs and
    run-first checks, the four commands run on both, and printed into PLAN.md; PR-66 not reached this session (it stays
    proposed). Printed: **P21.13** (the round takes line numbers; `StandardSink.plainRun`, and `mayQuit` is
    `!plainRun`; `Core.matchByLineFast_eq` proved for every core, line numbers included, its statement unchanged;
    `StandardSink.takesRuns`; `matchByLineFast_standard`), **P21.14** (`matchedRun` writes a plain run at once, proved
    equal to the default: `StandardSink.matchedRun_eq`) and **P21.15** (Q-85's task). `StandardSink.matchedRun_eq` is a
    theorem about the sink, not the matcher, so it does not join `RegexMatcher.matcher_spec`; it is part of
    `StandardSink.takesRuns`. Instructions over P21.12's binary: `one_invert` 0.652 after P21.13 and 0.135 after P21.14
    (0.70 G against rg's 0.77 G).
  - **The `IO` equality: "Add a later task for IO".** In `IO` the standard sink sits under `DrainSink`, whose
    `matchedRun` writes once a run where the loop writes once a line (the answer "Accept for runs" above), so
    `matchByLineFast_drain` has no twin for the standard sink: the round and the loop write the same bytes in other
    pieces. Proved now: the run law (`StandardSink.matchedRun_eq`) and the round's equality in every lawful monad
    (`matchByLineFast_standard`); checked: `Tests/SinkRuns.lean` compares the drained write with the per-line writes
    joined. A later task (a brief under PLAN.md step 4) states and proves the equality where writes join.
  - Statuses: Q-81 and Q-85 answered here and off the list. PR-21 "candidate 2 accepted for a run event only (A-75)". PR-66
    open. Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-86.
- **A-76 (PR-62 item 8; PR-21; PR-26; PR-65; PR-66; PLAN.md Phase 21, "Beside the steps"; 2026-12-04, the user,
  session 476).** After session 476's benchmark and profile (PROGRESS.md "Session 476"), the user: "ok so lets plan out the
  PR-62 now. Make sure to add all mentioned PRs to the plan file as "not planned" as well (except for PR-62, which we're
  going to run a planning session now on." Asked which of PR-62's unplanned items (items 1 to 6 are Phase 21's steps 1 to
  4), the user answered **"Item 8 only"**: the word-at-a-time scan for small needle sets, whose brief asks first for a
  probe of the whole search, candidates verified. Items 9 (system calls per file) and the two start-up briefs stay
  briefs. The other proposals session 476's report named (PR-21, PR-26, PR-65's remainder, PR-66) are listed in PLAN.md
  under "Beside the steps" as **not planned**: no marker, no task; each keeps its status here.
- **A-77 (Q-86; PR-67; PR-62 item 8; NP-2; Phase 18 rule 9; the FFI policy as amended by A-26; 2026-12-04, the user,
  session 476).** Asked Q-86 after the probe of PR-62 item 8 (PR-67: the best pure-Lean variant leaves the eight skip-scan
  cases 2.0 to 4.7 times rg), the user answered **"B: allow SIMD (Teddy in C)"**. Phase 18 rule 9 and section 1's "SIMD stays
  out of scope everywhere else" are amended for one more searcher: **Teddy** (`aho-corasick-1.1.4/src/packed/teddy/`), as C
  behind `@[extern]` with a Lean body, on A-26's terms: the Lean body is the definition and what the proofs are about, the C
  is checked against it by differential tests, and no theorem of `LeangrepProofs` breaks. Nothing else is allowed by it (no
  other SIMD, no other C). Where the module lives, the C file, the lint fence's new exception and the build are its planning
  session's to print. That session probes first: a C Teddy on PR-67's five needle sets, timed as PR-67's B was, against
  rg. The pure-Lean variant of PR-67 (option A) is not planned; its `memchr` half may ride with the Teddy step if the probe
  shows it helps where Teddy does not apply (one-byte sets). PR-67 answered; Q-86 off the list.
- **A-78 (Q-87; PR-68; PR-62 item 8; A-77; 2026-12-04, the user, session 477).** Asked Q-87 after the C Teddy probe (PR-68:
  the middle bar met, rg's order not; with rg's choice of searcher every eligible case 15.6% to 72.0% faster, only
  `one_needles_long` within 1.5 times rg), the user answered **"A: plan Teddy step"**: the next planning session writes the
  Teddy step in exact text, as PR-68's "What a step would be" sketches it (slim 128-bit and 256-bit and fat, rg's choice at
  run time; `Leangrep/AhoCorasick/Packed/Teddy.lean` with an `@[extern]` whose Lean body is `findAt`; `c/leangrep_teddy.c`;
  the lint fence's exception; a differential suite; a proof repaired, no theorem's statement changed). Option B's further
  probes (item 9, start-up under `-i`, the per-match cost) are not planned by this answer. PR-68 accepted; Q-87 off the list.
- **A-79 (PR-66; A-73; A-74; PLAN.md Phase 21, "The steps", step 5; 2026-12-05, the user, session 480).** With every printed
  task of Phase 21 `[x]` (P21.16 kept in session 479), the user asked for PR-66's planning session: "get me a prompt to start the
  planning session for PR 66". PR-66 is A-73's (2), the end of `Input` (the twin of `haystackStart`) with the engine's cost a
  match, which A-74 made a step of its own. **What the session did with it** (its reading, for the user to overrule): it took
  PR-66's three items in its order, (a) the prototype, (b) the semantics question, (c) the prefilters' locality, on A-72's
  pattern (nothing under `SRC/LEAN/CODE/`, `PROOF/`, `SPEC/`, `Tests/`, `c/` or `SRC/scripts/` changed on `main`; the work ran in
  scratch worktrees of `71892d5` with the collaborator's uncommitted rename in `RabinKarp.lean` applied); it calls the step
  **step 5** in PLAN.md's table (after step 4, as A-74 said "a step of its own after step 3"); it printed the two coherent
  pieces that need no `Api` change first (P21.17, P21.18) and left the end of `Input` itself to a brief, with its semantics
  route and its question (Q-88). PR-70 has the measurements and where the plan departs from PR-66.
  - Statuses: PR-66 "planned in part (A-79, PR-70)". PR-70 "planned". New open question: Q-88. Open questions: Q-19, Q-42,
    Q-43 and Q-88; numbering continues from Q-89.
- **A-80 (Q-88; PR-70 item 3; PR-66; A-79; PLAN.md Phase 21, step 5; 2026-12-05, the user, session 480).** Asked Q-88
  (how the specifications follow an end in `Input`), the user answered **"lets do A"**: the specifications' definitions read
  the cut. In `SPEC/LeangrepSpec/Defs/` the four definitions that read `input.haystack` (the NFA's `AcceptsFrom` in its
  search specification, `Matches` in the strategy's, `PrefilterSkips`, and `Input.Valid`, whose `end_le` becomes
  `input.end ≤ input.haystackEnd` with `input.haystackEnd ≤ input.haystack.size`) read `input.logical :=
  input.haystack.extract 0 input.haystackEnd`; no PRIMARY statement's text changes; each spec is proved from the same spec
  on the cut and one congruence lemma per engine; `specs.csv` and the category READMEs say "the haystack up to its end".
  Options B and C are not taken. The end of `Input` stays a brief (PLAN.md "Step 5"): its planning session prints it on
  this answer, after P21.17 and P21.18 are built. Q-88 off the list; open questions: Q-19, Q-42 and Q-43.
- **A-81 (A-80; A-79; A-73; PR-66; PR-70; PLAN.md Phase 21, step 5; 2026-12-05, the user, session 483).** With P21.17 and
  P21.18 built and kept (sessions 481 and 482), the user asked for the end of `Input`'s planning session: "get me a prompt
  to start the planning session for the end of Input part of PLAN.md". **What the session did with it** (its reading, for
  the user to overrule): it took A-80 as the specifications' semantics and split the end of `Input` by CLAUDE.md rule 7
  into pieces that each pass the four commands on their own, and printed the first, **P21.19**: the field `haystackEnd`,
  every search entry of `meta`, the PikeVM and the lazy DFA on `Input.toEnd` (the input cut at its end, a copy, when the
  end is below the haystack's size), `isImpossible` reading the end, the four definitions of `SPEC/LeangrepSpec/Defs/` on
  `input.logical` as A-80 says, and every spec re-proved from its proof on the cut, with no statement's text changed and
  the spec graph unchanged. It is behaviour-neutral (nothing sets an end). The engines' own reads of the end, the end set
  by the matcher (`coreMatches` on the buffer) and the replacer's captures stay a brief of step 5, measured on a
  prototype. PR-71 has the evidence and where the plan departs from A-80's and PR-70's wording.
  - Statuses: PR-66 "planned in part (A-79, PR-70; A-81, PR-71)". PR-70 "planned; its end of `Input` planned in part
    (A-81, PR-71)". PR-71 "planned". No new question; open questions: Q-19, Q-42 and Q-43; numbering continues from Q-89.
- **A-82 (A-81; A-80; A-73; PR-66; PR-70; PR-71; PLAN.md Phase 21, step 5; 2026-12-07, the user, session 485).** With
  P21.19 built and kept (session 484), the user asked for the planning session of "the rest of PLAN.md Phase 21, step 5:
  the engines' own reads of the end of `Input`", items (2) and (3) of step 5's brief, with the replacer's captures, an
  `Api` change, to be measured, prototyped and put to the user as a question ("Do not decide it yourself"). **What the
  session did with it** (its reading, for the user to overrule): it printed item (2) as two tasks over P21.19, each
  passing the four commands on its own: **P21.20**, the lazy DFA reads the end (`eoiFwd`, `fwdFinishRO` and the reverse
  start stop at `min haystackEnd hay.size`; `trySearchFwd` and `trySearchRev` search the input itself through
  `DFA.endInput`, which keeps the cut in three cases; the congruence lemmas `DFA.trySearchFwd_cut` and
  `DFA.trySearchRev_cut`; behaviour-neutral, no SPEC file touched, the spec graph unchanged), and **P21.21**, the matcher
  sets the end (`coreFind` and `coreMatches` on the buffer with `haystackEnd := stop`, no `Matcher.cutAt`;
  `one_only_matching_dense` 0.876 of P21.20's instructions). It did not print item (3), the PikeVM's own reads: split
  off by rule 7, and an all-native prototype showed it has no gain of its own (1.026 of P21.19's instructions on two
  Unicode word-boundary cases, which the PikeVM searches; it pays only through the replacer). The replacer's captures
  are **Q-89**. PR-72 has the evidence and where the plan departs from PR-71.
  - Statuses: PR-66 "planned in part (A-79, PR-70; A-81, PR-71; A-82, PR-72)". PR-70 "planned; its end of `Input`
    planned in part (A-81, PR-71; A-82, PR-72)". PR-71 "planned; P21.19 done and kept; its item (2) planned as P21.20
    and P21.21 (A-82, PR-72), its item (3) a brief waiting on Q-89". PR-72 "planned". New open questions: Q-89 and Q-90 (P21.20's
    gate on `ml_dense_4m`, PR-72 item 6). Open questions: Q-19, Q-42, Q-43, Q-89 and Q-90; numbering continues from
    Q-91.

- **A-83 (Q-89, Q-90; A-82; PR-72 items 5 and 6; A-63; PLAN.md P21.20, step 5's brief; 2026-12-07, the user, session
  485).** Asked Q-89 (the replacer's captures up to an end) and Q-90 (P21.20's gate on `ml_dense_4m`), the user
  answered **"Q-89 A, Q-90 B"**.
  - **Q-89, A.** grep-matcher's `Matcher` gains a method `capturesAtTo` (haystack, at, end, captures) whose default body
    cuts (`capturesAt` of `Matcher.cutAt haystack end`), as P21.12 added `foldMatchesTo` (A-73); `RegexMatcher`
    overrides it with an `Input` whose `haystackEnd` is the end, proved equal to the default; the replacer
    (`Printer/Util.lean`) calls it and no longer extracts. This is the `Api` change CLAUDE.md rule 4 asks the user for.
    Options B and C are not taken. Step 5's item (3) (the PikeVM's own reads, `meta`'s entries without `toEnd`) and the
    replacer are planned together by their planning session, each a task passing the four commands on its own, over
    P21.21 `[x]`.
  - **Q-90, B.** P21.20's gate is read as P21.2's was (A-63), in the session's reading (its own): the schedule is run and
    recorded; an eligible regression on one of the nine cases of the task's step 2 script whose `B/A` there is between
    0.99 and 1.01 (the same instructions) is **exempt**, recorded and not a failure, and needs no confirmation
    schedule; any other eligible regression is read by Phase 18's rules ("One confirmation schedule"). `ml_dense_4m` is
    expected to be exempt. P21.21's gate stays as printed (measured against P21.20, on which `ml_dense_4m` does not
    move). The exemption is for P21.20 only. Options A and C are not taken; the extra cycles stay a performance note.
  - PLAN.md: P21.20's step 4, step 6, "Gate" line and "Measured" paragraph say so; step 5's brief and row 5 of "The
    steps" carry Q-89's answer. Statuses: PR-72 "planned; Q-89 and Q-90 answered (A-83)". Q-89 and Q-90 off the list;
    open questions: Q-19, Q-42 and Q-43; numbering continues from Q-91.

- **A-84 (A-83; A-82; PR-66; PR-72; PLAN.md Phase 21, step 5; 2026-12-07, the user, session 488).** With P21.21 built
  and kept (session 487), the user asked for the planning session of "the rest of PLAN.md Phase 21, step 5 (the
  PikeVM's own reads and meta's entries without toEnd, and the replacer's captures through capturesAtTo, A-83)":
  item (3) of step 5's brief and Q-89's answer, each piece its own task passing the four commands on its own, the
  order decided from what is measured, a gate that cannot hold put to the user as Q-91. **What the session did with
  it** (its reading, for the user to overrule): it printed item (3) as one task, **P21.22** (the PikeVM's byte and
  sparse transitions and its look-around read the end, `LookMatcher.matchesTo`; `PikeVM.endInput` and
  `Meta.Regex.endInput` keep the cut only where a search could read past the end; the PikeVM's internal theorems
  restated on `input.logical`, a congruence over `searchImp`, and `meta`'s four searches proved equal on an input and
  its cut; behaviour-neutral outside; no statement, docstring, README or `specs.csv` changes, but the regenerated spec
  graph gains 14 edges, **Q-92**, on which P21.22 waits). It comes first because the replacer needs it (without it
  `meta`'s `toEnd` copies the buffer at each capture search). It did not print the replacer's captures: **split off by
  rule 7** (PLAN.md step 5's brief keeps it, with its measurements): Phase 18 rule 1 asks for a theorem that the new
  `replaceAll` equals the old, and the prototype's interpolation and `bytes.extract` read the buffer where the old read
  the copy, which needs clamps to the end, not yet written. Neither piece reaches Phase 18 rule 4's gain on the
  measurements: **Q-91**. PR-73 has the evidence and where the plan departs from the brief.
  - Statuses: PR-66 "planned in part (A-79, PR-70; A-81, PR-71; A-82, PR-72; A-84, PR-73)". PR-70 "planned; its end of
    `Input` planned in part (A-81, PR-71; A-82, PR-72; A-84, PR-73)". PR-71 "planned; P21.19 done and kept; its item
    (2) planned as P21.20 and P21.21 (A-82, PR-72), both done and kept; its item (3) planned as P21.22 (A-84, PR-73)".
    PR-72 "planned; Q-89 and Q-90 answered (A-83); P21.20 and P21.21 done and kept; its brief planned in part as
    P21.22 (A-84, PR-73), the replacer's captures a brief". PR-73 "planned". New open questions: Q-91 and Q-92. Open
    questions: Q-19, Q-42, Q-43, Q-91 and Q-92; numbering continues from Q-93.
- **A-85 (Q-91, Q-92; A-84; PR-73 items 6 and 7; PLAN.md P21.22, step 5's brief; 2026-12-07, the user, session 488).**
  Asked Q-91 (how to read the gates of P21.22 and of the replacer's captures) and Q-92 (P21.22's regenerated spec graph,
  14 edges more), the user answered **"Q-92 A, Q-91 B"**.
  - **Q-92, A.** The spec graph's change is accepted: P21.22 as printed, its patch carrying the regenerated
    `SPEC/dependencies.json` and `SPEC/DEPENDENCIES.md` (`regex_is_match_correct` and `regex_half_search_correct` gain
    `lazy_dfa_fast_find_same` and the three memchr specs, the two `fast_line_search_same_*` the three memchr specs; no
    class changes, no statement, docstring, README or `specs.csv` change). P21.22 no longer waits. Option B is not
    taken.
  - **Q-91, B.** The rules as they stand: P21.22 is kept on "no eligible regression" (preparation, Phase 18 rule 4); the
    replacer's second task names `one_dense_captures` as its target and needs an eligible gain, and if it has none it
    is `[~]` and undone while P21.22 stays, its cost recorded under "Performance notes". Options A and C are not taken.
  - PLAN.md: P21.22's "Depends on", "Gate" and "Done when" lines, the task sentence, row 5 of "The steps" and step 5's
    brief say so. Statuses: PR-73 "planned; Q-91 and Q-92 answered B and A (A-85)". Q-91 and Q-92 off the list; open
    questions: Q-19, Q-42 and Q-43; numbering continues from Q-93.
- **A-86 (D-004; 2026-12-08, the user, session 489).** The user asked to move the toolchain from `v4.35.0-rc3` to
  `v4.35.0`. Asked whether to do so although commit `376f82f` recorded that VeriLib's builders pin `v4.35.0-rc3` (and
  `v4.36.0` on Linux only) but not `v4.35.0`, the user answered **"Bump everything"**: `SRC/LEAN/lean-toolchain` and
  both `lean_toolchain` lines of `veriapps-build.toml` name `leanprover/lean4:v4.35.0`. If VeriLib's builders still
  lack `v4.35.0`, a release build fails until they pin it; the port's own build and tests do not depend on it.
  - **Undone on `main` the same day (the user).** The user then asked for the bump on a branch of its own and `main`
    back on `v4.35.0-rc3`: the bump is commit `5e23d37`, kept on the branch `toolchain/v4.35.0`; `main` names
    `v4.35.0-rc3` again (lean-toolchain, `veriapps-build.toml`, CLAUDE.md). The bump was already on `origin/main`, so
    `main` undoes it with a new commit; merging the branch later does not reapply it (`git revert` the undoing commit
    instead).
- **A-87 (PR-74; the VeriApps conventions of CLAUDE.md; A-71; 2026-12-09, the user, session 490).** Shown the review of the
  30 PRIMARY specs against the VeriApps page of certificate 6137 (PR-74), the user asked to make the change, and ruled:
  - **What PRIMARY means.** "Properties about the big abstractions of the code, things that a human would care about if
    they were looking for an alternative and would like to check if the implementation is correct." PRIMARY is a
    judgement, no longer the root of the spec graph: a spec's class is the marker of its docstring, which
    `SRC/TOOLS/SpecGraph.lean` now reads (`UNMARKED` if neither). A PRIMARY spec may be used by another spec's proof
    (`glob_set_matches_exactly` is); a SECONDARY spec may be used by none. CLAUDE.md "VeriApps conventions" says so.
  - **Order.** The revision goes before P21.22, whose printed patch is re-checked on the new SPEC files and graph (a
    note at the top of P21.22).
  - **The gitignore spec.** The composed statement attempted now: done, `gitignore_matching_rule_decides` (PR-74 item 3).
  The session applied the definition (the user's review table had `ignore_sources_combine` as "demote" and the three
  `fast_line_search_same_*` as "merge into one"; under the new definition the first is PRIMARY, since the precedence of
  overrides, ignore files and types is what a user checks, and the three are SECONDARY, a fast version equal to a plain
  one, so no merged spec: both changes are the session's, put to the user for confirmation). The result: 7 PRIMARY
  specs (`regex_is_match_correct`, `line_match_check_correct`, `candidate_line_search_correct`,
  `matcher_built_from_patterns`, `glob_set_matches_exactly`, `gitignore_matching_rule_decides`,
  `ignore_sources_combine`) and 63 SECONDARY; no statement changed, no spec or theorem removed. The 71 `primary-spec`
  markers of A-71 (the proof library's own notion, one a definition) are untouched.
- **A-88 (the spec review of 2026-12-10; A-87; 2026-12-10, the user, session 491).** A review of the 7 PRIMARY specs and
  the 30 SECONDARY specs they rest on found, and the user asked to fix:
  - **`TranslatesWF` is false.** `[^\x{D7FF}\x{E000}]` translates (as in Rust: rg 15.2.0 and leangrep both match U+D7FF,
    the gap-pair quirk `char_class_negation` states) to the class `[0-D7FE][D7FF-E000][E001-10FFFF]`, which is not
    `CanonU`, so not `WF`; `¬ TranslatesWF` was proved in a scratch file (with one `native_decide` for the evaluation).
    `matcher_built_from_patterns` and `no_match_contains_line_terminator` assumed it and so held vacuously. They now
    assume `GrepRegex.TranslatesWFOn config patterns` (`SPEC/LeangrepSpec/Defs/GrepRegex/Config.lean`): the
    translator's output for the one pattern text `ConfiguredHIR.new` translates is well formed. A weaker hypothesis,
    so a stronger theorem; patterns like the one above are outside it, and the English says so. `TranslatesWF` is
    deleted (nothing used it any more); suite `regex-spec` pins the counterexample.
  - **`candidate_line_search_correct`** quantified the byte `b` over every branch, so for a matcher with no line
    terminator and no never-matching byte (`(?s-u:.)` built with no line terminator) it allowed any result, an error
    included. `b` is now in the candidate branch only (the proof used it there only). The spec also states the batched
    scan the searcher runs (`scanCandidateLines`) equals the one-line-at-a-time search: new SECONDARY spec
    `scan_candidate_lines_same` (the theorem `RegexMatcher.scanCandidateLines_eq`, already proved).
  - **`ignore_sources_combine`** now also states `matchedDirEntry`, the walker's entry point, which adds the hidden-file
    rule after the three sources.
  - **English:** the C behind `@[extern]` (libc's memchr and memrchr, Teddy) is named as a tested assumption in every
    spec whose subject runs it (`regex_is_match_correct`, `line_match_check_correct`, `candidate_line_search_correct`,
    `regex_half_search_correct`, `lazy_dfa_forward_search_correct`, the four memchr/memrchr specs, the prefilter and
    literal-alternation specs) and in the Correctness README; `regex_is_match_correct` says look-around is decided by
    leangrep's own look-around matcher; `lazy_dfa_forward_search_correct` names its byte-level empty matches and its
    unanchored-start hypothesis; `gitignore_last_rule_decides` its non-empty file.
  Each statement change makes the theorem stronger or adds a conjunct; none is weakened. Not done: an independent
  definition of look-around, and a per-finder `TwoWayAgrees` (a compiled fuzz of 2,000,000 cases found no
  disagreement); the searcher and printer stay unproved (Correctness README).
- **A-89 (PR-75; 2026-12-10, the user, session 491).** The user asked: "I want to be able to write a theorem that says
  that the printed lines are exactly the matching lines". Shown what exists and what is missing, the user chose: **plain
  output first** (`rg PAT FILE | cat`: no path, no line number, no colour, no context, no `-v`, `-c`, `-o`); **the reader
  path** the program runs for a file (`searchReaderWith`, its decoder and line buffer), for every way the reader splits
  the input, not the slice path alone; and **a proposal and plan this session**, the first task if time allows. Planned
  as PLAN.md Phase 22 (P22.1 to P22.8); P22.1 (the statement's definitions and suite `printed-lines`) done in session
  491. Statuses: PR-75 "accepted (A-89), planned as Phase 22". New open questions Q-93 (whether Phase 22 goes before
  P21.22) and Q-94 (a difference from rg on a CRLF-aware anchor, found while checking the statement). Open questions:
  Q-19, Q-42, Q-43, Q-93 and Q-94; numbering continues from Q-95.
- **A-90 (Q-93, Q-94; PLAN.md Phase 22, P22.9; 2026-12-10, the user, session 491).** To Q-93 (whether Phase 22 goes
  before P21.22) the user said "lets do phase 22 first": Phase 22 is done before P21.22, whatever the file order. To
  Q-94 (two differences from rg: `(?R)[ab]\r$` prints lines rg does not, and the "literal not allowed" message
  writes `\r` as `\x0d`) the user said "lets make a fix be one of the tasks on their own": planned as P22.9, after
  P22.1 and before P22.2. Session 491 then found both causes. The first: Rust's grep-regex extracts no inner literals
  when the regex is accelerated, and Rust counts as accelerated the reverse strategies the port lacks (D-006) and
  Teddy with needles of 3 bytes or more, which the port's `isFast` does not; the port's inner-literal regex then
  confirms each candidate line without its terminator, where a CRLF-aware `$` after a consumed `\r` holds. Output
  differs only for CRLF-aware anchors, so the fix asks Rust's question for those patterns only (P22.9 says why not for
  all). The second: `Error.toString` uses Lean's `repr` where Rust uses `{:?}`. Statuses: Q-93 and Q-94 answered;
  Q-94's differences "to be fixed by P22.9". Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-95.
- **A-91 (the VeriApps certificate's Challenge; 2026-12-10, the user, session 491).** The certificate's Lean
  Comparator (local_validate `challenge/core`) checks the proofs against a Challenge the project ships, no longer
  against `specs.csv`: `SRC/LEAN/SPEC/Challenge.lean` imports `SPEC/Challenge/Correctness/<Topic>.lean` (topics in
  `specs.csv` order), and each topic states one claim per PRIMARY spec, `theorem LeangrepProofs.<name> :
  LeangrepSpec.<name> := sorry`, under the spec's PRIMARY docstring (the certificate's English for it). The user chose
  the shape: the Challenge imports the SPEC module of its topic (and through it CODE) and copies only the statements of
  the `LeangrepProofs/Specs/` theorems; it never imports PROOF, which declares the same names. So a claim's formal
  statement is the Prop `LeangrepSpec.<name>`, whose meaning is in SPEC. `SPEC/Challenge/` is in no `lean_lib`, so
  `lake build` and the probe never build it, and `scripts/lint.sh` exempts it from the `sorry` check. Whenever a
  PRIMARY spec or its docstring changes, the Challenge changes with `specs.csv` (which the comparator no longer reads;
  kept for the site's readiness check). The comparator parses every file the claimed proofs import and refuses a
  command it cannot classify, so the two `run_cmd` blocks that aliased Two-Way's private constants as `memTW.*`
  (`GrepRegex/PrefilterCut.lean`, `RegexAutomata/Hybrid/Dfa.lean`) are gone: `Leangrep/Memchr.lean` makes `preFind`
  and `TwoWay.matchRight`, `smallStep`, `largeStep`, `findSmall`, `findLarge` public, with the termination lemmas
  `matchRight_ge`, `smallStep_ge` and `largeStep_ge` (an exception to "a `private` lemma they need": the proofs use
  them), and the proofs name them directly. The code is unchanged.
- **A-92 (the two reviews of 2026-12-11; A-88, A-91; 2026-12-11, the user).** Two reviews of commit 94ee307
  (`claude-review-2-leangrep.md`, a spec review, and `reverse-lamport-leangrep.md`, a reverse-Lamport audit, both
  untracked) were checked against HEAD. Several of their findings were already fixed by A-88. The user asked to fix
  the English that still says something other than the Lean or the binary; no statement or proof changes:
  - `regex_is_match_correct`: "the regex engine's yes/no check (regex-automata's is_match)", not "leangrep's
    top-level" one, since only glob regexes run it (`Regex.isMatch`, called from `Globset`); the settings are any with
    `utf8Empty` off and leftmost-first; its working memory is the one the regex's own *unanchored* searches leave
    (every `Regex.CacheOf` constructor has `hno : input.anchored = .no`).
  - `candidate_line_search_correct`: the bytes are those the matcher *lists* as never part of a match (the Lean's
    `nonMatchingBytes`), not every byte that cannot be in a match. It and `line_match_check_correct` now name their
    `RegexMatcher.CacheOf` hypothesis.
  - `matcher_built_from_patterns`: the parsed form is the translator's output with the line terminator removed
    (`stripFromMatch`, as rg): for `abc\sxyz` the translator's HIR matches `abc\nxyz` and the matcher's does not.
    Several patterns are joined into one text (`(?:p1)|(?:p2)`, as rg), and a pattern that closes its group changes
    the others: with `-e 'a)(?x)(?:' -e 'c d'` rg 15.2.0 and leangrep both match `cd`, not `c d` (run). Not proved;
    added to the Correctness README's open obligations. The wiring of `-x`, `-w` and `HiArgs.matcher` is named as
    read from the code.
  - `glob_set_matches_exactly`: globs match by their parsed form; glob text parsing is tested, not proved.
  - README.md: parity "apart from" TESTING.md's known divergences (D-022 shown with `-o`: rg prints `.` twice,
    leangrep `bar..`, run); `--hyperlink-format` by its last value, and `--help`/`--version` print as in rg (both run:
    the same as rg); difftest's elapsed times are normalised; a subset of rg's engines (no dense DFA, one-pass,
    backtracker or reverse strategies: D-006, D-022).
  Declined: the spec review's Lean restatements on `HiArgs.matcher` (a definitional step; and they assume
  `TranslatesWF`, which A-88 proved false, so as written they would be vacuous and no longer elaborate) and its
  reading-rule verdicts; the audit's hyperlink and `--help` counterexamples (leangrep does what rg does). Left for a
  proposal: the specs `every_pattern_kept` and `gitignore_add_line_aligned` the spec review drafts.
- **A-93 (the Linux test report of 2026-12-09; D-015, A-3; 2026-12-14, the user, session 492).** A VeriApps test
  report on the 0.1.0-poc.1 Linux download ran 74 checks: 72 passed (36 command lines byte-identical to rg) and two
  failed. (1) `--version` printed `0.1.0`, not the release's `0.1.0-poc.1`. The user chose `0.1.0-poc.1`:
  `Version.generateDigits` and `lakefile.lean` carry the release tag's version and are bumped with every tag (the
  offline release build cannot see the tag). (2) Every stderr line started with `rg: `. It now starts with
  `leangrep: ` (`Messages.eprintlnLocked`, the one place every message, error and log line goes through), a
  deliberate difference from Rust's `messages.rs` within D-015, which compares no stderr text. The log targets
  (`rg::flags::parse`, ...) keep Rust's module paths. Committed on `main`, after A-91 and A-92 (merged from
  `veriapps-challenge`, PRs #5 and #10).
- **A-94 (leangrep_feedback.pdf, a VeriApps review of 13-14 Dec 2026; A-93, D-015; 2026-12-14, the user,
  session 493).** The review (untracked, at the repository root) had 20 findings on the store page, the certificate
  (5501, commit `80cb8a85`) and the Linux download. The site's half is planned in `veriapps-site-plan.md` and VAL-2
  (no Security, Privacy or Stability specs) is deferred to `val2-categories-plan.md` (both untracked, at the root).
  The user's choices for leangrep's half:
  - **The next release is `0.1.0-poc.2`**: `Version.generateDigits` and `lakefile.lean` say so (A-93's rule: they
    carry the release tag's version).
  - **leangrep never presents itself as rg or ripgrep.** The messages that said "ripgrep" now say leangrep (no
    pattern, nothing searched, the `-V` and `--pcre2-version` descriptions). The attribution "port of ripgrep 15.2.0"
    stays (`--version`, `--help`), and `RIPGREP_CONFIG_PATH` stays (rg's config interface). A log record
    (`--debug`, `--trace`) names the Lean code that logs, "the Lean pattern, pointing at the correct file" in the
    user's words: `DEBUG|Leangrep.Core.Flags.Parse|SRC/LEAN/CODE/Leangrep/Core/Flags/Parse.lean:260: ...` where it
    was `DEBUG|rg::flags::parse|crates/core/flags/parse.rs:89: ...`. The format and messages stay rg's. Lean 4.35 has
    no source-line built-in and an elaborator would need `import Lean` in CODE, so each call writes its module, file
    and line as literals, and `scripts/lint.sh` checks them (and that no string in CODE names rg or ripgrep, the
    attribution aside). The log tests mask the line numbers (`unpin`), which lint checks for every call.
  - **Error texts match rg's** (LIN-2, LIN-3): `RegexSyntax/Error.lean` ports `error.rs`'s `Formatter` (the pattern
    with `^` under the error, `~` lines for a pattern over several lines), and an `IO.Error` prints as Rust's
    `io::Error` (`No such file or directory (os error 2)`, one line: `Os.IO.displayError`, an instance above the
    standard library's). The v4.35 runtime lower-cases the first letter of the `strerror` text; `displayError`
    capitalises it back (every glibc text starts with a capital). Compared with rg 15.2.0 by hand: identical apart from
    the `leangrep: ` prefix. D-015 still compares no stderr text; the Lean suites pin these.
  - Also: `--help` names the refused flags (LIN-4, generated from `supported := false`); the release archives carry
    `SRC/packaging/README.release.md` as their README, not the repository's (STORE-6), and require `LICENSE`;
    expected failures are labelled where a suite prints them (VAL-6) and TESTING.md names a quick subset;
    `gen-specs-csv.py --check` runs in CI (VAL-3).
  - **Accepted deviations from the VeriApps Guide** (review lines G1, G16): the working files (CLAUDE.md, PLAN.md,
    PROGRESS.md, ...) stay at the root, and the C files stay in `SRC/LEAN/c` (the lakefile and lint name that
    folder), not `SRC/NATIVE`.
  - Already done before the review was written, released with the next certificate: LICENSE with the upstream
    notices (STORE-1, LIN-5), the full version and the `leangrep: ` prefix (STORE-9, LIN-1; A-93), and 7 PRIMARY specs
    in place of 30 (VAL-1, VAL-4; A-87, A-88).
- **A-95 (the review check of 2026-12-14; A-92, A-94; 2026-12-14, the user, session 494).** The four reviews
  (`review-1.md`, `claude-review-2-leangrep.md`, `reverse-lamport-leangrep.md`, `leangrep_feedback.pdf`, all untracked)
  were checked against `main` (`6143475`). Seven items had no fix, no record and no plan:
  1. the Guide's architecture figure (G16);
  2. long, technical spec descriptions (G19);
  3. G11–G13;
  4. the `specs_csv.py` name (G6);
  5. `line_match_check_correct` omitting `i ≤ hay.size` (reverse-lamport, S02);
  6. `gitignore_add_line_aligned` and `every_pattern_kept` (review 2, "left for a proposal" by A-92);
  7. `LEANGREP_NO_INNER_LITERALS` unnamed in `matcher_built_from_patterns` (review 2).

  The links that stay tested, not proved (`TwoWayAgrees`, `RegexAgrees`, `TranslatesWFOn`, the parser and translator,
  the walker, glob and .gitignore text, the trusted C, tier B) were written up as briefs U1 to U8 in
  `unproved-assumptions-plan.md` (untracked, at the root). The user's choices:
  - **Deferred to that file as U9:** `gitignore_add_line_aligned` (a SECONDARY spec discharging `hlen`) and
    `every_pattern_kept`. Its literal-only case is to be PRIMARY; its general case goes with U4 (the parser).
  - **G19:** each PRIMARY description is now a claim, then "Holds for:", "Assumes (checked by tests, not proved):" and
    "Not proved:" lists. Same content, plainer words; no statement changed by it.
  - **G6, and the Challenge as the standard:** the Challenge (`SPEC/Challenge.lean`, A-91) is the standard for the
    certificate's claims, and `specs.csv` is maintained alongside it "for now"; both must be right. So the generator
    is not moved to `SRC/TOOLS/specs_csv.py`. Instead `SRC/scripts/gen-specs-csv.py` (both modes, `--check` in CI) also
    checks that the Challenge has one `theorem <name> : LeangrepSpec.<name> := sorry` per PRIMARY spec in its topic's
    file, under the same docstring, and that `SPEC/Challenge.lean` imports every topic file. CLAUDE.md's VeriApps
    conventions say so.
  - **`line_match_check_correct`'s `some i` branch now states `i ≤ hay.size`.** The proof had the bound already
    (`inputMatch_range_iff`), so this is a stronger statement, as are `shortestMatchAt_spec` and `matcher_spec`. Its
    description says "a match inside the text", which the Lean now gives.
  - **`matcher_built_from_patterns`'s description names `LEANGREP_NO_INNER_LITERALS`.** With it set, the program
    searches with the matcher minus its shortcut regex, which is still `Built`: the `fast` field holds trivially and
    no other field reads `fastLineRegex`.
  - **Accepted deviations from the VeriApps Guide:** G11–G12 (the port keeps ripgrep's structure: searcher, sinks,
    printer, not one state type with one command function; D-005) and G13 (walking, reading, searching and printing
    run in IO; the regex, glob and ignore core is pure).
  - **G16:** README.md has an architecture figure: how a search runs, which modules have proved specs, the three
    trusted C files, CODE/SPEC/PROOF.
- **A-96 (the 0.1.0-poc.2 release; A-93, A-94, A-95; 2026-12-14, the user, session 495).** VeriApps releases leangrep
  from `main`: the site's `releases/sources.json` is to track `main`, not `veriapps/standard-layout`. That branch
  (avrevic's PRs #11 to #13) was `main` at `5a43a76` plus `CHANGELOG.md` only, so it was merged into `main` with no
  conflict, keeping his commits. Its 0.1.0-poc.2 entry said the release adds only the Mac download, with "no change to
  the code or its proofs"; after A-93 to A-95 that is false, so the entry now lists the review's fixes as well and
  keeps his Mac bullet. The user's choices:
  - **Linux and macOS.** 0.1.0-poc.2 ships both; the user checks the Mac download (Developer ID signature,
    notarization) on a Mac. `veriapps-build.toml` is unchanged: its `signing` line describes the recipe's own ad hoc
    signature, which VeriLib replaces with its Developer ID signature (to be confirmed by avrevic).
  - **No `v*` tag is pushed.** `.github/workflows/release.yml` would publish a second, unsigned Linux binary on
    GitHub; the VeriApps download is VeriLib's.
  - The error texts the entry describes were compared with rg 15.2.0 by hand on 2026-12-14: no pattern, a missing
    file (`… No such file or directory (os error 2)`) and an unclosed group (the pattern with `^` under it) print
    the same apart from the `leangrep: ` prefix.
  *Amended by A-98 (2026-12-17): `CHANGELOG.md` now lists the review's fixes under 0.1.0-poc.2.1, not 0.1.0-poc.2
  (Q-95).*
- **A-97 (Windows x86-64; D-014, D-030, A-40; 2026-12-15, the user, session 496).** leangrep builds and runs on
  Windows 10 1903 and later, x86-64 (PR #15). What differs there is in the IO layer and the C shims; nothing in SPEC or
  PROOF changed, and every Lean change is under `System.Platform.isWindows`, so Linux and macOS do what they did.
  - **Shim.** `c/leangrep_os_windows.c` replaces `c/leangrep_os.c` on Windows (lakefile): the same functions over the
    wide Win32 API, plus three only Windows needs (reopening a Lean handle on a path, the process's arguments and
    environment in place of `/proc`, ANSI colours on a console). Names are WTF-8, so a lone surrogate can be listed
    and opened again; paths get the `\\?\` prefix, so 260 characters do not limit them. A name-surrogate reparse
    point (symbolic link, junction) is a symlink, as in Rust's std; inode = file index, device = volume serial. `stat`
    of a path that is not a disk file (NUL) fails, as Rust's `metadata` does.
  - **Paths are Windows' own, as rg's.** An argument is kept as typed and the walker joins names with `\`
    (`Os.IO.join`, Rust's `Path::join`: none after `/`, `\` or a bare drive, so `C:` gives `C:c.txt`). The proved
    matchers split on `/` only, so they get a copy with `/` (`Os.IO.slashed`: walker entries, `add_parents`,
    `add_child`, the current directory, `--sort path` components), as globset's `normalize_path` does off Unix.
    `--path-separator` replaces `\` too (`printer/src/util.rs`). `Ignore/Pathutil.parent` (no spec or proof uses it)
    takes a drive as a root, as `Path::parent` does: `C:`, `C:/`, `//?/C:/` and the shim's network root `?:/` have no
    parent. A lone surrogate is printed as U+FFFD (`to_string_lossy`), in `--json` too.
  - **rg's Windows branches:** the hidden attribute hides a file (`is_hidden`); `path_equals` has no inode shortcut
    (`never_equal` is `false` off Unix); the path colour is cyan; a missing `TERM` counts as a console; a closed
    standard stream is detected through the shim; `ERROR_NO_DATA` (`EINVAL` in the C runtime) is a broken pipe; git's
    home is `%USERPROFILE%`.
  - **Checked** on a Windows 11 VM against rg 15.2.0's `x86_64-pc-windows-msvc` build:
    `SRC/packaging/windows/test_windows.py` (56 checks, expected output that of rg.exe, which passes them all but three
    error texts) and 50 cases of `testdata/fixtures/tree` compared with rg.exe (stdout, exit code, presence of stderr).
    `lake test` and `difftest.sh` run on Linux only.
  - **Not ported:** error texts are the C library's, not Windows' (`Permission denied (os error 13)` for rg's
    `os error 32`; D-015 compares no stderr); hyperlinks' Windows forms; `lake test` is not run on Windows.
  - **Release:** `veriapps-build.toml` builds `windows-x86_64` with `SRC/packaging/windows/release.ps1` (Lean's own
    clang, the MinGW-w64 headers unpacked from MSYS2 packages), and checks it with `test_windows.py`.
- **A-98 (0.1.0-poc.2.2; A-93, A-96, A-97; 2026-12-17, the user, session 497).** PR #16 (jinxinglim, commit `ff32cd0`),
  after the VeriApps review of 15-16 Dec 2026, accepted with this entry added:
  - **Version.** `lakefile.lean` and `Doc/Version.lean` say 0.1.0-poc.2.2. The release VeriApps calls 0.1.0-poc.2.1
    printed `0.1.0-poc.2`. Both places are still kept by hand (A-93), and `SRC/packaging/check_version.py` makes them
    agree: CI runs it after the build, and it fails when the built `leangrep --version` does not start with
    `leangrep <lakefile version> ` (STORE-10). It cannot tell whether either is the version being released.
  - **`SRC/TOOLS/specs_csv.py`.** The VeriApps Guide's name for `SRC/scripts/gen-specs-csv.py` (`--check`,
    `--output FILE`): a wrapper that runs the script from the repository root, from any working directory. CI's
    specs.csv step runs `specs_csv.py --check` (VAL-3). `gen-specs-csv.py` stays the command that does the work.
  - **`CHANGELOG.md`.** A 0.1.0-poc.2.1 entry (2026-12-15) holds the review's fixes (A-93 to A-95) and Windows (A-97);
    the 0.1.0-poc.2 entry keeps LICENSE, the 7 Challenge claims and the Mac download. This matches the tree: the fixes
    are not ancestors of `5a43a76`, the base of avrevic's branch, which has LICENSE and the 7 claims. It holds only if
    VeriLib built 0.1.0-poc.2 from that branch (Q-95).
  - **The download's README** gives the speed as about 2.2 times rg's time on average over the 54 benchmark cases
    (session 487's geometric mean, as README.md says), up to about 7.5 times, and up to about 10 times on some
    searches of one large file, measured on a Mac. The last two figures are the PR's: no table in this repository
    records them (Q-96).
  - Open questions: Q-19, Q-42, Q-43, Q-95 and Q-96; numbering continues from Q-97.
- **A-99 (Q-95, Q-96; A-96, A-98; 2026-12-17, the user, session 497).** The user's answers:
  - **To Q-95:** VeriApps' 0.1.0-poc.2 was built from avrevic's `veriapps/standard-layout` (`5a43a76` plus
    `CHANGELOG.md`); the user cannot check it and takes it as so. `CHANGELOG.md` stays as PR #16 wrote it: the
    review's fixes (A-93 to A-95) under 0.1.0-poc.2.1, LICENSE, the 7 claims and the Mac download under 0.1.0-poc.2.
    A-96's sentence that the 0.1.0-poc.2 entry lists the fixes is superseded.
  - **To Q-96:** the 7.5 and 10 times figures were measured on Jin's (jinxinglim's) MacBook; no table of them is in
    this repository. The README keeps them for now. Once PR #16 and the `veriapps-review/error-messages` PR are both
    merged, the user runs the benchmark on a Mac of their own, and a session records that table (PROGRESS.md
    "Performance notes") and puts its figures in `SRC/packaging/README.release.md` (and `CHANGELOG.md` if it quotes them).
  - Open questions: Q-19, Q-42 and Q-43; numbering continues from Q-97.
- **A-100 (two error messages; D-015, D-027, A-94; 2026-12-17, the user, session 497).** PR #17 (jinxinglim, commit
  `145cf00`), after the VeriApps review of 15-16 Dec 2026, accepted with the items below added:
  - **"Is a directory".** Lean's `IO.Error` text comes from libuv (`uv_strerror`), which calls `EISDIR` "illegal
    operation on a directory". `Os.IO.displayError` writes out the `strerror` text for code 21 off Windows, so reading a
    folder as a file prints rg's `Is a directory (os error 21)`: with `-f`, `RIPGREP_CONFIG_PATH` and `--ignore-file`.
    Other libuv texts that differ from `strerror` (a symlink loop: "Too many symbolic links encountered", rg's "Too many
    levels of symbolic links") are left as they are.
  - **`--ignore-file DIR`** also lacked rg's `line 1:`: Rust's `GitignoreBuilder::add` tags a read error with the line
    its `lines()` loop failed on, and `addPath` tagged none. It now tags a read error after the open with line 1
    (`Ignore/IO/Gitignore.lean`; the file is read whole, so a read error after some lines says line 1 too, a `ponytail`
    comment). Found while checking this PR; test `extras add folder` in suite `ignore-dir`.
  - **`--sort created`** (always refused, D-027) gives leangrep's own reason, "leangrep does not read creation
    times", in place of Rust's "creation time is not available on this platform currently": the system may well keep
    creation times, and rg reads them where it can. A deliberate difference from Rust's text (D-015 compares no
    stderr); `Core/Flags/LowArgs.lean`'s header and TESTING.md's "Known divergences" row say so.
- **A-101 (a build without warnings; A-87, A-91; 2026-12-17, the user, session 498).** `lake build` printed 480
  warnings and the test driver 1; all are fixed without changing behaviour, and the build is to stay at 0. The rules:
  - **Deprecated lemmas** take the name Lean gives as the replacement (`if_pos` is `ite_eq_left`, `if_neg`
    `ite_eq_right`, `dif_pos` `dite_eq_left`, `dif_neg` `dite_eq_right`: same signatures).
  - **A simp argument** the linter reports unused is removed.
  - **An unused name** in CODE, PROOF or Tests is prefixed with `_` (`_h`), as the linter suggests. The linter does not
    see uses in `decreasing_by` or `clear`: those lines name the prefixed variable (`_hj`, `_h`, `_hsum`). An unused
    `include`d section variable is dropped with `omit … in`, and the theorem's calls drop the argument.
  - **In SPEC**, a named hypothesis no statement refers to is written as an anonymous premise (`… (i : Nat),
    hay.size < USize.size → …`, the body in parentheses when it is an `↔`). The proposition is the same up to binder
    names: a hash of every `LeangrepSpec` constant's type and value (Lean's `Expr.hash` ignores binder names) is
    unchanged, and so are the spec graph, `specs.csv` and the Challenge, which names the defs only. The plan offered
    `_hsz` instead. The plan came back unedited, so the default was taken: undoing it means redoing the SPEC commit.
- **A-102 (closed standard descriptors: `F_GETFD`, not `fdinfo`; D-014's P10R.6, D-030; 2026-12-17, the user,
  session 499).** A colleague's `leangrep -h` printed nothing in her terminal and exited 0; `leangrep -h | head` worked.
  Cause: `Cli.closedAtStart` took the `O_CLOEXEC` bit of the `flags:` line of `/proc/self/fdinfo/<fd>` as "closed at
  startup". That line shows the open file's flags, not the descriptor's close-on-exec bit. A pty peer made by
  `ioctl(TIOCGPTPEER, O_RDWR|O_NOCTTY|O_CLOEXEC)`, as GNOME Terminal and other VTE terminals make it, keeps `O_CLOEXEC`
  in those flags when the shell inherits it through `dup2` (`open(2)` strips it, so a pty from `openpty` or a file does
  not show it). Every descriptor of such a terminal read `flags: 02000002`, so leangrep replaced stdin, stdout and
  stderr with `/dev/null`. Reproduced here with a VTE-made terminal: `fdinfo` says `02000002`, `fcntl(1, F_GETFD)` says
  0, leangrep wrote 0 bytes to the terminal.
  - **Rule now:** a standard descriptor was closed at startup if `fcntl(fd, F_GETFD)` fails or has `FD_CLOEXEC`
    (`Os.IO.isClosedFd`, shim `leangrep_os_fd_cloexec`). An inherited descriptor never has the bit, since exec would
    have closed it. What the runtime puts on a closed one has it: measured with v4.35.0-rc3, a closed stdout is
    libuv's `epoll_create1(EPOLL_CLOEXEC)`. `Cli.closeOnExec`, the `fdinfo` parser, is gone. This also works on macOS,
    which had no `/proc` and took every descriptor as inherited; Windows keeps its check (nothing open there).
  - **Tests:** `difftest.sh` has `t_pty`: stdin, stdout and stderr one terminal made with `TIOCGPTPEER` and
    `O_CLOEXEC`, its screen compared with rg's. Four cases in `testdata/diff/core-edge.sh` (three failed before the
    fix: leangrep printed nothing). `Tests/HiArgs.lean` checks `closedAtStart 999` (nothing open) and keeps
    `closedAtStart 0`.
### PR-11 A lazy DFA for patterns with no selective literal (2026-11-22, session 147, status: accepted, option A, A-21; planned as PLAN.md Phase 17)

P12.12 measured (PROGRESS.md session 147; `tools/dfaprobe/DfaProbe.lean`, target `dfa_probe`):
rg's own limits (`config.rs`: `dfa_state_limit` 1,000 NFA states, `dfa_size_limit` 1 MiB, which
`meta/wrappers.rs` divides by 4 for the forward and by 2 for the reverse dense DFA) keep the
dense DFA away from exactly the cases that are PikeVM-bound here: `\w{5}\s+...` (five words)
has 7,945 NFA states, so rg never builds a dense DFA for it and runs its **lazy** DFA
(`hybrid/`, 1,000 MB cache). Built without limits, the dense forward DFA of the five-word
pattern has 15,897 states (8.1 MB, 2.0 s to build; the reverse DFA 13,115 states, 11 s), and a
scan of the whole 15.6 MB `one.txt` visits **77** of those states. The lazy DFA would build 77.

| Pattern (over `one.txt`, forward half searches) | NFA states | Dense DFA under rg's limits | DFA search | PikeVM search |
|---|---|---|---|---|
| `\w{5}\s+\w{5}\s+\w{5}\s+\w{5}\s+\w{5}` | 7,945 | gives up (size limit) | 0.43 s (unlimited build) | 2.74 s |
| `\w+\s+Error\s+\w+` | 660 | gives up | 0.45 s (unlimited build) | 2.13 s |
| `\p{Greek}` | 25 | 49 states, 12.6 KB | 0.45 s | 1.40 s |
| `[A-Z]+Error` | 10 | 17 states, 1.2 KB | 0.48 s | 1.45 s |

(`\s` is written `[\s--\n]`, as rg's matcher removes `\n`.) The matches and checksums agree
in every case. Two limits of the numbers: the Lean DFA loop costs 28 ns a byte, so the
speed-up is 3 to 6 times, not rg's 50 times (the loop is a later optimisation, not this
proposal); and the probe measures the search only, not the per-line work around it.
Unicode word boundaries: the DFAs quit on a non-ASCII byte only for a pattern with `\b` or
`-w` on Unicode; 57 of the bench tree's 817 files, and `one.txt`, contain such bytes, so for
those patterns a dense or lazy DFA would hand those files to the PikeVM (rg does too).

- **Option A (recommended).** Port `hybrid/` (the lazy DFA: `dfa.rs` 4,434 lines of which about
  2,000 are code, `id.rs`, `search.rs`, `regex.rs`, `error.rs`) on the determinizer that Phase
  15 and 16 already ported (`next`, state building, byte classes, `Automaton`), in `meta`'s
  `Core` as rg has it: hybrid first, the PikeVM on a give-up or a quit. Staged: forward only
  first (enough for every search that needs no match start: line selection, `-c`, `-l`), then
  the reverse DFA (`-o`, colour, `--replace`, `--vimgrep`). Cost: 4 to 6 sessions. Expected:
  `tree_no_literal` 2.86 to about 0.5 s, `one_no_literal` 2.71 to about 0.5 s,
  `tree_unicode_greek` 1.37 to about 0.5 s, `one_surrounding_words` likewise (all by the
  DFA loop's speed; rg 0.03 to 0.04 s).
- **Option B.** A dense DFA in `meta` (the first reading of the task). Not recommended: under
  rg's limits it covers only `\p{Greek}` and `[A-Z]+Error` (the small NFAs: a gain of 3 times,
  to 0.45 s), and its build time is 2 s for the five-word shape unlimited, longer than the
  PikeVM's whole search.
- **Option C.** Keep these shapes PikeVM-bound (D-006's standing): 1.4 to 2.9 s on the bench.
- Touches D-006 and D-024 (amended, not replaced) and `Meta/Strategy.lean`; no `Api.lean`
  change. Rule 5: it is a port of `hybrid/`, so the Rust file structure is kept.
- **Accepted in session 149 (A-21).** Two statements above were corrected by D-031: the
  expected times (they came from one scan on a dense DFA built beforehand; a cache per call
  costs more, PR-12), and "no `Api.lean` change" (true for a cache per call; a cache kept
  between calls changes the `Matcher` contract, PR-12). The staging became Phase 17's six
  tasks.

### PR-13 Model the stack's capacity in the lazy DFA's memory count (2026-11-23, session 152, status: accepted, option A, A-23; done in P17.3b, session 152)

Rust's `Cache::memory_usage` adds `stack.capacity() * 4` (`hybrid/dfa.rs:2021-2038`); the port's
cache has no stack and adds 0 (D-031, P17.2). P17.3 traced the consequence against Rust's own
searches: 142 of 3,848 records, all with a give-up policy, give up at another offset (or clear
when Rust gave up) unless the port's capacity is lowered by exactly 16 bytes, a `Vec` of four
IDs. Every other record agrees, answers and clear counts. No output of `leangrep` depends on it
(a clear loses no information, a give-up falls back to the PikeVM).

- **Option A.** Model it: `Util.Determinize.epsilonClosure` reports its deepest stack, and the
  cache keeps the capacity a `Vec` would have (that depth rounded up to a power of two, at least
  4, kept for the life of the cache, `reset` included) and adds four times it. The test's
  16-byte allowance goes. Cost: half a session. Gain: Rust's clear points and state IDs after
  a clear, which P17.2 and P17.3 cannot compare today.
- **Option B (the standing choice).** Keep the approximation. The test accepts a record that
  agrees once the capacity is lowered by exactly 16 bytes, and fails any other difference.
- Touches D-031 (amended) and `Hybrid/Dfa.lean`, `Util/Determinize.lean`; no `Api.lean` change.
- **Accepted in session 152 (A-23): option A.** Done the same session (PLAN.md P17.3b). One correction
  to the text above: "that depth rounded up to a power of two" is not `Vec`'s rule, and a model that
  followed it fails 149 of the search records; `extend` reserves exactly its length when that is more
  than a doubling (D-031 has the rule and the numbers).

### PR-12 A lazy DFA cache that outlives one search (2026-11-23, session 149, status: accepted, option A, A-22; planned as PLAN.md P17.6a and P17.6b)

Rust's `meta::Regex` owns a pool of caches (`meta/regex.rs:251`), so the lazy DFA built by
one search is there for the next search, line and file. In the port a `Matcher` method is a
pure function (`Leangrep/Matcher.lean`), `RegexMatcher` calls `Meta.Regex`'s plain searches,
and each of those makes a new cache (`Meta/Regex.lean`, "Searches on a fresh cache"; the
Performance note "A new cache per `meta` search" has asked for this since P3.11). D-031 has
the measurements: a kept cache scans `one.txt` in 0.16 s; dropped per 64 KiB buffer 0.27 s,
per 19 KB file 0.36 s, per line 28.9 s (five-word pattern; 9.7 s and 1.8 s for the two
smaller NFAs). The searcher's fast path makes long calls, so P17.5 gains most of the lazy
DFA without this; the slow path (`shortestMatch` per line), candidate lines (`isMatch` per
line), files with many matching lines and the printers (a search per printed line) make
short ones.

- **Option A (recommended).** Thread the matcher's cache through its callers.
  - `Matcher` (`Leangrep/Matcher.lean`, grep-matcher's contract): a cache type (an
    `outParam`; `Unit` for a matcher without state), `newCache : M → Cache`, and every
    method that searches (`findAt`, `capturesAt`, `shortestMatchAt`, `findCandidateLine`,
    `findWindow`, `findCandidateLineWindow`, and what is derived from them) takes the cache
    and returns it with its result. Rust passes `&mut Cache` at the same places, one level
    down, inside the pool guard.
  - `Searcher/Api.lean`: the search of a slice or a reader takes the cache and returns it;
    the searcher's `Core` state holds it beside the matcher.
  - `Printer/Api.lean`: a sink keeps a cache for its own searches (`findIterAtInContext`,
    the replacer) and gives it back with the sink.
  - `Core/Search.lean` (I/O): the worker keeps the caches from one file to the next.
  - `RegexMatcher`'s cache is `Meta.Cache` (one more for the fast-line regex), through the
    `*With` searches `Meta.Regex` already has. `RegexAutomata/Api.lean` does not change.
  - Cost: 2 to 3 sessions; every caller of a `Matcher` method changes (the searcher's core
    and glue, three printers, `Printer/Util.lean`, the test matchers). No output changes.
    PLAN.md P17.6.
- **Option B.** No change: a cache per call. The cost is what P17.5 measures; the cases it
  cannot keep from slowing down stay on the PikeVM.
- **Option C.** A mutable cell inside the regex, as Rust's pool is. Not recommended: it needs
  `unsafe`, `@[implemented_by]` or FFI in the pure core, which part 1 forbids and Phase 13
  relies on.
- Not covered by any option: globset's regex strategy calls `meta` once per path through
  its own pure contract (`walk_ignore_rules`, 2.9 s); it would need the same treatment in
  `Globset/Api.lean`.
- Touches D-005 (the pure core stays pure under A and B), the contracts listed, and the
  Performance note "A new cache per `meta` search". Option A needs nothing from Phase 17
  (it threads the `Meta.Cache` that exists, the PikeVM's tables today), so it can be done
  before the lazy DFA is put into `meta`, and then P17.5 is measured on kept caches.

### PR-14 Phase 13: a theorem roadmap and the first proof project (2026-11-23, session 158, status: accepted, A-24; planned as PLAN.md Phase 13)

Asked by the user: which Lean theorems to write first, so that the shipped code is known correct
where it matters and its hot paths can be replaced with confidence; the target is rg 15.2.0's
speed (`-j1 --no-mmap`, D-009) wherever feasible. Investigation and design only: no file under
`Leangrep/`, `Tests/` or `testdata/` changed. Evidence (fresh profiles of `76d635b`, a prototype,
typechecked statements) is in PROGRESS.md session 158 and in
`/home/semar/.cache/leangrep-baselines/phase13-roadmap/`.

**Where the tree stands.** No `theorem` or `lemma` in `Leangrep/`, `Tests/` or `Main.lean`. 90
`partial def`s; D-020's caution holds: a `partial def` does not unfold, so nothing below it can be
proved until it is total. A `private` helper cannot be named from another file (checked:
`Leangrep.Memchr.findByte` is an unknown identifier outside `Memchr.lean`). Lean core v4.35.0 is
enough for the first three candidates (`omega`, `grind` proves the `UInt64` ring steps, `simp`;
`Std.Do`/`mvcgen` is there for `do` loops): no Mathlib. `Array.qsort` is total but has no lemmas;
`Array.mergeSort` has `mergeSort_perm` and `pairwise_mergeSort`.

**A bug this investigation found (not fixed here: the pass is design only).**
`AhoCorasick/Packed/RabinKarp.lean`, `RabinKarp.new`: `hash2pow := 1 <<< (hashLen - 1).toUInt64`.
Lean's `<<<` on `UInt64` takes the shift modulo 64; Rust builds the value with `hashLen - 1`
single shifts (`rabinkarp.rs:65-68`), which is 0 from `hashLen` 65 on. So with every needle of
65 bytes or more the rolling hash is wrong after the first window and `findAt` only finds a
needle at the position the search starts from. Seen on the binary: two `-e` literals of 71 bytes
with different first bytes, on a file where they occur on lines 2, 4, 5 and 6: rg prints the four
lines, exit 0; leangrep prints nothing, exit 1. With 64-byte needles the two agree. Two SHA-512
hex digests in `-F -f` are such a case: rg prints both lines, leangrep none. Fix: build `hash2pow` as Rust does, by a loop of
`<<< 1`; add the case to a case file and to suite `automata-prefilter`. `prefixIds`, `suffixIds`
and `matchAt` do not roll the hash and are not affected. This is the lemma
`updateHash_hashRange` of the first project failing its hypothesis.

**Ranked candidates.** "Statement" names a declaration of the scratch files (`sketch/*.lean`),
all of which elaborate against this checkout with `sorry` for the proofs, except where "proved"
is said. Times are this session's (`bench.sh`, best of 3 or 5), shares are of profile samples.

1. **The packed multi-needle search is the leftmost-first occurrence.** (First project, below.)
   - Code: `RabinKarp.new`, `findAt`, `findFrom`, `matchAt`, `checkBucket`, `prefixIds`, `suffixIds`.
     Callers: `Prefilter.Choice.find`/`«prefix»` (`.rabinKarp`), so `Meta.Pre.search` (the exact
     span), `PikeVM.searchLoop` and `Hybrid.Search.findFwdImp`/`fwdAfter` (only `span.start`), the
     inner-literal regex of `GrepRegex.RegexMatcher.candidateLine`; and `Globset.Strategy.prefix`
     and `.suffix`.
   - Statement: `findAt_eq_some_iff`, `findAt_eq_none_iff`, `matchAt_eq_some_iff` under `WF rk pats`,
     and `new_wf`. Reference: an independent specification (`IsLeftmostFirst`: smallest start in
     `[pos, min stop hay.size)`, then smallest needle index, the needle ending by the stop).
     Domain: every needle set `new` accepts, every haystack and bounds.
   - Evidence: `findFrom` and `checkBucket.go` are 88% of `one_literal_casei` (2,472 of 2,822
     samples, 30 runs), 84% of `one_alternate`, 83% of `one_alternate_casei`, 64 to 68% of the
     three `tree_*` twins; these six cases are 8 to 15 times rg. And the bug above.
   - Optimization: a skip on one byte set at a fixed offset `k < hashLen`, verified by `matchAt`
     (`offsetSet_sound`: a position whose byte at `k` is outside the set starts no needle).
     Measured on a prototype over `one.txt` (15.6 MB, same needles as the CLI builds, same
     matches and checksum): 76.1 to 6.9 ms (`-i Utf8Sequences`, 8 needles), 77.8 to 9.1 ms (the
     4-way alternation), 98.1 to 27.3 ms (its `-i` form, 34 needles, 9 bytes in the set), 85.4 to
     11.4 ms (`-i` of `fn`, `fo`, `fi`), 86.7 to 18.9 ms (`-i` of `the`, `and`). **It loses on long
     needles of common bytes**: two needles of 60 bytes, `e` repeated and a space repeated, 76.1 to
     334.7 ms, because `matchAt` hashes `hashLen` bytes at every candidate. So the first
     implementation chooses per needle set (the skip when the set at the best offset is rare by
     the rank table or the window is short, else the rolling scan), or verifies a candidate needle
     by needle. Every choice equals the specification, so it is a heuristic that cannot change an answer.
   - Run before proving (`falsify/Falsify.lean`): the specification as an executable search against
     `findAt` and `matchAt`, all needle sets of one and two strings of 1 to 3 bytes over two letters
     (and every seventh set of three), all haystacks up to 6 bytes, every `pos` and `stop` in 0..8:
     12,385,548 comparisons, 0 mismatches. Fixed-seed sets on 400-byte haystacks: 0 mismatches of
     1,800 at each hash length 1, 2, 3, 8, 31, 32, 33, 63, 64; 1,217 to 1,228 of 1,800 at 65, 66, 71
     and 100 (the bug, and nothing else).
   - Effort: small to medium. The rolling-hash half is **proved** (`sketch/Rolling.lean`, 60
     lines, core only, axioms `propext`, `Classical.choice`, `Quot.sound`); `findFrom` made total
     elaborates (`sketch/Total.lean`). Left: the bucket invariant of `new`, `checkBucket`, the scan.
   - Remaining assumption: that the needles' leftmost-first occurrence is the regex's match
     (literal extraction: `Seq.isExact`, `optimizeForPrefixByPreference`). Tested
     (`automata-prefilter` against the PikeVM, the case files), not proved: candidate 3.
2. **`memchr`, and the lines built on it.**
   - Code: `Memchr.memchr`..`memrchr3` (`findByteFrom`, `rfindByteFrom`: `partial`, `private`);
     `Searcher.LineStep.next`, `Lines.locate`, `Lines.count`; callers `Core.findByLineFast`,
     every `for line in stepper.matches buf`, `detectBinary`, `countLines`, the one-byte
     prefilters, `memmem.Prefilter.find`.
   - Statement: `memchr_eq_some_iff`, `memchr_eq_none_iff`, `memchr_extract` (a bounded search is
     the search of the extracted slice, shifted), `LineStep.next_spec`, `locate_zero_spec`,
     `count_append`. Independent specification (first index; the lines of a buffer). It needs
     the hypothesis `hay.size < USize.size`: true of every array at run time, not provable in
     Lean (`findByte`'s `-- unreachable` branch is this).
   - Evidence: `memchr` is 67% of `one_miss` (272 of 404 samples, 30 runs: 9 of its 18 ms),
     40% of `one_literal_word` with `Lines.count` another 28%, 24% and 16% of `one_dense`, 22% and
     18% of `one_surrounding_words`. These plain-literal cases are 3 to 5 times rg.
   - Optimization: an `@[extern]` over libc's `memchr`/`memrchr` with the proved Lean loop as its
     body (the FFI policy's own rule; Q-21), and counting line terminators in `[a, b)` without
     the `extract` copy. Expected effect is a hypothesis: at most the shares above.
   - Effort: small. The total `findByteFrom` elaborates with a five-line termination proof.
   - Remaining assumption with an extern: the C function equals the Lean body (suite `memchr`).
3. **What each caller needs from a prefilter.** Three contracts, not one:
   `Pre` needs the exact leftmost-first span (`Choice.find_exact`); `Core`'s engines read only
   `span.start`, so they need "no needle occurs before the candidate, and `none` means none
   occurs" (`Choice.find_sound_skip`), where false positives are harmless; the inner-literal regex
   needs "a line that matches contains a candidate", and `findByLineFast` confirms it with the
   main regex. Includes `memmem.find = memmem.findNaive` (`memmem_find_eq_naive`; the naive search
   is the test oracle today). Two-Way's own correctness (the critical factorization) is the
   expensive part, weeks rather than days; the skip of its packed-pair prefilter is cheap and is
   what a faster scan needs. Evidence: `memmem.Prefilter.find.go` 17 to 36% (cumulative) of the
   literal cases, `TwoWay.findLarge` 21% of `ml_dense_4m`.
4. **`meta`'s dispatch, fallback and cache reuse.** `Core.search_eq_nofail`: for a set `Valid` of
   caches (those `createCache` makes and the searches leave; `Hyp`), given that the lazy DFA
   agrees with the PikeVM when it answers and that the PikeVM's answer is the same on every valid
   cache, `Core.search` returns the PikeVM's match and a valid cache whether the lazy DFA answers,
   quits or gives up; the same for `searchHalf`, `isMatch`, `searchSlots`. Validity must be a
   hypothesis: on a cache that is not the regex's the PikeVM does not answer at all (run: with
   `hybrid := false`, `\w+z` on `abcz` gives `0..4` on `createCache` and an index panic on
   `default`). This preserves an existing implementation: the PikeVM is the
   reference (D-022: leftmost-first, not rg's `ReverseSuffix` bounds), and the two hypotheses stay
   tested (62,894 oracle searches, 1,642 fixed-seed comparisons), not proved: proving them is
   determinization against a semantics of the NFA, a project of its own. What the callers
   observe: `findCandidateLineWindow` and `shortestMatch` (`searchHalfWith`) observe that a match
   exists and which line holds its end; `findAt`/`findWindow` (`searchWith`) observe spans (`-o`,
   `--column`, colour, `--json`, `-U`); `capturesAt` (`searchCapturesWith`) observes slots (`-r`).
   Optimization: the loop that reads cached transitions (`Hybrid.Search.scanFwd`, pure, `partial`)
   with `USize` indices and inlined lookups, equal to today's by a refinement lemma. Evidence:
   `scanFwd` with the two lookups it calls (`DFA.nextStateUntagged`, `ByteClasses.get`) is 44% of
   `one_no_literal`, 37% of `tree_no_literal` and 55% of `tree_unicode_greek` (3 to 4 times rg).
5. **Glob sets return exactly the matching rule indices; gitignore takes the last.**
   `GlobSet.matchesCandidate_spec` (the strategies of P12.10a/b against one regex per glob, the
   implementation before them) and `Gitignore.matchedStripped_spec` (precedence reads only the
   index set). The suffix strategy's `component` form puts one index in two strategies, so the
   deduplication in `matchesCandidate` is load-bearing. **The statement needs a hypothesis that a
   run found** (`falsify/GlobCheck.lean`, 40 globs by 40 paths, gitignore's options and the
   defaults, each glob alone and the whole set): 16 of 3,280 comparisons differ, all on a path
   whose last component is `..` (`**/..` and `*.` on `..`, `x/..`, `a/..`): `Pathutil.fileName`
   gives such a path no basename, as Rust's `file_name` does, so the basename and extension
   strategies say no where the glob's regex says yes. Without those paths: 0 of 3,034. The walker
   never asks about such a path (an entry's name is never `..`), which is an assumption about the
   caller, and the port agrees with Rust here; nothing to fix. Evidence: `walk_ignore_rules` is 125 times
   rg (3.14 s against 0.025), 89% of 9,442 samples in `PikeVM.searchImp`: 600 of its 1,000 rules
   are regex-strategy globs, each searched per path on a new cache. The first fix needs no
   theorem (a cache per glob set, an `Api` proposal; or a multi-pattern search). A theorem-backed
   one reuses candidate 1: skip a regex glob whose longest literal run does not occur in the path.
   Proving the strategies against the regexes needs a semantics of the regex engine; the
   reachable form is a token-level semantics of `Globset.Token`, leaving `tokensToRegex` to the
   golden data (`glob.jsonl`).
6. **A run of lines sunk as a block.** For `-v` with no context and for `-c`, sinking the lines
   of a range one by one equals one block operation. Chunk independence is false in general
   (the line buffer's capacity changes what binary detection sees, D-005, P10R.3), so the
   statement is per buffer and carries the binary and `maxMatches` checks. Evidence:
   `one_invert`, `out_invert_8m` and `one_every_line` are 10 to 21 times rg and allocator-bound
   (`mi_free`, `lean_alloc_small_object_core`, `lean_dec_ref_cold`: 31 to 39% flat). Most of this
   needs no theorem: see "Without theorems".
7. **Interval sets and UTF-8 sequences** (Phase 13's own list). `new_canonical`, `mem_new`,
   `mem_union`, `mem_intersect`, `mem_difference`, `mem_negate`, stated for the two range types
   the port has (`ClassBytesRange`, `ClassUnicodeRange`): the classes `Interval` and `Bound` carry
   no laws, so a statement over any instance would be false. `toArray_matches_iff`: some sequence
   matches `bytes` exactly when a prefix of `bytes` is the encoding of a scalar value in the range
   (`Utf8Sequence.matches` tests a prefix). They protect every character class
   and every Unicode class in the NFA, and they are the base of any later semantics of the HIR;
   they move no benchmark today (`Utf8Sequences.next` is 13 to 15% of `start_unicode`'s 63 ms).
   `canonicalize` sorts with `qsort` (no lemmas: use `mergeSort`); `Utf8Sequences.next` is `partial`.

Phase 13's four candidates, sorted: interval sets are a prerequisite; UTF-8 sequences protect
behaviour directly and could support a compile-time change; the glob translator cannot be proved
before a semantics of the regex engine exists and is restated at the token level (5); gitignore
matching is cheap once the glob set's index contract holds, and protects which files are searched.

**Without theorems** (costs the profiles show that need engineering, not proofs): the Rabin-Karp
fix above; the per-line path from `Core.sinkMatched` through `callSink`, `DrainSink.step` (16% of
`one_invert`), `StandardSink.withWriter` and `writePrelude` (24%), each line allocating in every layer;
the fixed cost of one search through the lazy DFA (`Core.searchHalf` is 32% of `one_every_line`,
one search per line); `walk_ignore_rules`' cache per path; the lookups not inlined in `scanFwd`;
the `extract` in `countLines`.

**First project: candidate 1.**
- Statements (elaborated, `sketch/RabinKarpSpec.lean`):
  `theorem findAt_eq_some_iff (rk) (pats) (wf : WF rk pats) (hay) (pos stop) (m) :
  rk.findAt hay pos stop = some m ↔ IsLeftmostFirst pats hay pos (min stop hay.size) m` and
  `new_wf : RabinKarp.new pats = some rk → WF rk pats`.
- Smallest piece useful alone: `updateHash_hashRange` (proved): the rolling update is the hash of
  the next window when `hash2pow = pow2 (hashLen - 1)`. It is what the build breaks today.
- Lemmas in order: `go_step`, `go_done`, `hashRange_succ`, `hashRange_succ_left`,
  `updateHash_hashRange` (all proved); `hashRange_of_occurs`; `verify_iff`; `new_wf` (after the
  fix); `checkBucket_eq_some_iff`; `findFrom` by induction on `stop - pos` with the invariant
  `hash = hashRange hay pos hashLen`; `findAt_eq_some_iff`/`_none_iff`; `matchAt_eq_some_iff`;
  then `prefixIds`/`suffixIds` (all needles at one end, in ID order); then `offsetSet_sound` and
  the new scan equal to `findAt`.
- Where: a second Lake library, `LeangrepProofs`, in this repository, importing `Leangrep` and
  nothing else (D-020 asks for a separate library; Mathlib is not needed here). `leangrep` never
  imports it, so the binary is unchanged. `scripts/lint.sh` already forbids `sorry` in every
  `.lean` file. `lake build LeangrepProofs` becomes a fifth command of "Build and test".
- Changes to the port it needs: the `hash2pow` fix; `findFrom` total (`termination_by stop - pos`);
  `private` off `idsWhere`. Then the new scan as the search of `Choice.rabinKarp`, with
  `matchAt` unchanged and `isFast` still false, so no strategy choice changes. It is not Rust's
  (Teddy is SIMD, out of scope): a rule 5 deviation with the reason "no SIMD".
- Differential tests: the whole of `scripts/difftest.sh`, plus new cases: needles of 65, 71 and
  128 bytes; one needle a prefix of another in both orders with `-o`; a hash length of 1, 2 and
  3; `-i` literals; a match across the 64 KiB buffer boundary and at the first and last byte;
  `-F -f` lists; each with `-c`, `-o`, `--column`. In `lake test`: the new scan, `findAt` and a
  naive search on fixed-seed haystacks over a two-letter alphabet (collisions, needles of 1 to 80 bytes).
- Benchmark: `one_literal_casei`, `one_alternate`, `one_alternate_casei`, `tree_literal_casei`,
  `tree_alternates`, `tree_alternates_casei`; controls `one_literal`, `one_miss` (memmem, must not
  move), `start_literal` and `compile_words_*` (start-up: the tables are built per regex),
  `one_dense` (output), and two new controls for the dense sets above (`-i` of `fn`, `fo`, `fi`;
  two long needles of common bytes), which must not get slower. Metrics: best of five and paired batches (PR-7); `-P 30` sample counts of
  `RabinKarp.findFrom` and of the new scan; the kernel alone on `one.txt` (76 ms today). From the
  measured kernel, a hypothesis for the cases: 98 to about 30 ms, 105 to about 36, 127 to about 56.

**Milestones.**
1. Fix `hash2pow`, with its case in a case file. Guarantee: rg's output for needle sets of 65
   bytes and more. Needs no decision beyond this proposal.
2. Candidate 1's theorems, then the new scan. Gap: six cases at 8 to 15 times rg, 64 to 88% of
   their samples in the code the theorem covers.
3. Candidate 2's theorems, then the extern if Q-21 allows it. Gap: the plain-literal cases at 3
   to 5 times rg, 40 to 68% of their samples in `memchr` and `Lines.count`.
What would change the order: Q-21 answered yes puts 3 before the scan of 2 (smaller, and it
touches most cases); a profile after 2 that shows `matchAt` dominating the 34-needle case asks
for a second offset before 3; a total `findByteFrom` that moves `one_miss` by more than the
noise (8%) stops 3 until the cause is known; an accepted cache for glob sets that brings
`walk_ignore_rules` under 50 ms leaves candidate 5 as correctness only.

**What needs the user's word** (rule 4): the proof library and its build command; making the
`partial def`s on a proof's path total and dropping `private` from the helpers a proof must name
(behaviour unchanged; the benchmark is the check); a scan that is not Rust's; Q-21 and Q-22.

### PR-15 Phase 13's four original candidates: statements run and corrected, a ranking, the first project (2026-11-23, session 159, status: accepted, A-25; planned as PLAN.md P13.17 to P13.21 and the new text of P13.15 and P13.16)

Asked by the user: turn Phase 13's four original candidates (interval sets, UTF-8 sequences, glob
translation, gitignore matching) into a theorem roadmap: for each, the code and its production
callers, a primary statement, the smallest first theorem, what stays outside the guarantee, and
the optimization a proof would license; then a ranking and one first milestone. Investigation and
design only: no file under `Leangrep/`, `Tests/`, `testdata/` or `scripts/` changed, and PLAN.md
is unchanged.

PR-14 ranked these four last (its candidates 5 and 7) and PLAN.md gives them one opening task
each, P13.15 and P13.16, whose statements "elaborate but have not been run". This pass ran them.
**Phase 13 rule 1 fixes a task's statements, so every correction below is a proposal**: nothing
in P13.15 or P13.16 was edited. Evidence (programs, outputs, statements, proof probes) is in
`/home/semar/.cache/leangrep-baselines/phase13-four/`; PROGRESS.md session 159 lists it. Tree
`21a5916`, binary sha256 `034e030f4bebc72f`, rg 15.2.0 `d006acfe51619144`.

Labels used below: **typechecked** (elaborates against this checkout, proof `sorry`,
`sketch/Statements.lean`), **run** (an executable form compared with the code, counts given),
**proved** (a scratch proof with no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`).
Anything with no label is a sketch.

**What the runs found.**
1. **Three statements printed in P13.16 are false.**
   - `mem_new` and `new_canonical`: `IntervalSet.new #[⟨5, 3⟩]` is `#[⟨5, 3⟩]`. `isCanonical` is
     vacuous on one range, so `canonicalize` returns it as given; the set has no member where the
     statement's right side has 3, 4 and 5 (run: 8,053 and 9,013 of 20,000 fail on ranges with
     bounds in either order). No caller builds such a range (`ClassBytesRange.new` orders the
     bounds), so the statements need `r.start ≤ r.end` as a hypothesis, not the `min`/`max` form.
   - `mem_negate_unicode`: **negation is not complement across the surrogate gap, in the port and
     in rg 15.2.0 alike.** `isContiguous` compares `u32` values, so a range ending at U+D7FF and
     one starting at U+E000 are never merged; `negate` then builds the gap between them from
     `increment` (U+D7FF to U+E000) and `decrement` (U+E000 to U+D7FF), which `create` reorders
     into the range `D7FF..E000`. Seen on both binaries (`neg/run.sh`): `[^\x{D7FF}\x{E000}]`
     matches the lines holding U+D7FF and U+E000; `[^\p{Cn}\p{Co}]` matches them too (one is `Cn`,
     the other `Co`); `[\x{D7FF}\x{E000}&&[^\x{D7FF}\x{E000}]]` is not empty. The port agrees
     with the oracle, so the specification was wrong, not the port (Phase 13 rule 2; Q-23).
2. **`negate` needs the canonical form, not only sortedness** (run, bytes: 13,733 of 20,000 fail on
   sorted but adjacent ranges; the same mechanism as the gap). `intersect` and `difference` need
   only sorted and disjoint ranges; `union`, `push` and `caseFoldSimple` only ordered bounds.
3. **The forward NFA compiler relies on an order nobody checks.** Rust's `Utf8Compiler::add`
   asserts `prefix_len < ranges.len()`; the port dropped the assert ("`Utf8Sequences` over sorted
   class ranges guarantees" it, `Compiler.lean` header) and `addSuffix` reads `ranges[0]!` of an
   empty slice if it fails. The condition holds (run) for every class whose ranges are sorted and
   disjoint, including the non-canonical results of `negate`, and fails for 3,320 of 6,000
   classes with unsorted or overlapping ranges. So it is a theorem with a hypothesis that the
   interval-set theorems supply.
4. **A byte-level semantics of glob tokens, written without the regex, agrees with Rust.** It was
   run in two forms: a program over path offsets, and the inductive `Matches` below transcribed
   branch for branch (an inductive does not run). Each against Rust globset's recorded answers
   (`testdata/golden/glob.jsonl`): 0 of 118,456 (glob, options, path) differ. The first against
   the port's regex per glob, 3,644 globs by 1,387 paths under five option sets: 0 of 25,271,140;
   the second against the first on the same grid: 0 of 25,271,140. Each match strategy's claim:
   0 of 705,188 (gitignore's options) and 806,124 (the defaults) on paths with a file name; 52 and
   512 failures on paths ending in `..`, in the extension and required-extension strategies
   (session 158 saw the basename strategy too). The glob set as a whole (752 globs): 0 of 1,364
   paths, five times. **The order of the cascade in `MatchStrategy.new` is load-bearing**:
   `Glob.prefix` and `Glob.suffix` also answer for a glob that is all literals (`a` has the prefix
   `a` and the suffix `a`), and there the claim is false (path `aa`: 3,936 of 362,824 and 3,590
   of 365,552 fail when the claim is keyed on the extractor; 0 when `g.literal = none`). Only the
   literal strategy coming first keeps the two right. The other four extractors hold on their own.
5. **gitignore's rule selection is proved as P13.15 prints it** (`probe/Probe2.lean`, 25 lines),
   and the precedence between overrides, ignore files and file types is proved equal to a
   six-line function (`probe/Probe3.lean`, 8 lines). The early-`return` loop is a `List.find?`.
6. **`walk_ignore_rules` is three rule shapes.** Timed with each fifth of its 1,000 rules alone
   (`--files` on the 746-file tree, best of 3): no rules 17 ms, names 18, extensions 18, `w*`
   834, `*w` 1,455, `**/w/*.[ch]` 847, all 3,096 (rg: 7 to 23). The three shapes are the regex
   strategy and 3,079 of the 3,096 ms. `Meta.Core.createCache` is 221 of the case's 9,442 samples
   and `PikeVM.searchLoop` 8,169: **PR-14's "a cache per glob set" would recover about 2%** with
   the PikeVM; the time is the searches themselves. With the lazy DFA turned back on and one
   cache kept per glob (the upgrade path `Glob.lean` names; measured in `walk/Proto.lean`), the
   600 rules cost 313 ms on the walk's 894 paths where today's route costs 2,762: nine times
   better, still one search per rule and path.
7. **PROGRESS.md's case-folding note names the wrong patterns.** `(?i)\W` takes 8.8 ms against
   `\W` 9.0, and `(?i)[^a]` 6.4 against `[^a]` 6.5 (best of 7; a Perl class is not folded, and a
   negated class is folded before it is negated). The cost needs a wide range that is not
   negated: `(?i)[\x{100}-\x{10FFFF}]` takes 43.1 ms, rg 5.8.

**What blocks a proof today** (each is a port change a task must name, Phase 13 rule 7).
- `while` and `repeat` do not unfold (`probe/Probe1.lean`: the goal stops at `forIn { }`, which
  is `Lean.Loop.forIn` over `repeatM`). In these areas: `Globset.Pathutil.rfindByte` (under
  `fileName` and `fileNameExt`, so under every `Candidate`), `Parser.parseClass`,
  `Utf8Compiler.compileFrom`.
- `partial`: `Utf8Sequences.next` and `toArray`, `Tokens.tokensToRegex`, `Parser.parse`,
  `Gitignore.matchedPathOrAnyParents`, `Ignore.parents`, `removeMatchingBytes`,
  `stripFromMatchAscii`.
- `private`: `Interval.lo`, `Interval.hi`, `isCanonical`, `canonicalize`, `splitContinuation`,
  `literalString`, `Strategy.isMatchRe`, `GlobSet.addTo`, `Ignore.accumulate`.
- The library: `Array.qsort` has no lemmas (`Array.mergeSort` has `mergeSort_perm` and
  `pairwise_mergeSort`); `LawfulBEq ByteArray`, `EquivBEq ByteArray` and `LawfulHashable ByteArray`
  do not exist, and every `Std.HashMap` lemma asks for the last two; `ByteArray.toList` has no
  lemma to `data.toList` (statements use `p.data.toList`). `String.toByteArray_push` exists.
- Bit masks: `bv_decide` proves `(x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F) → x ≤ y → (x ||| 0x3F) < y` in
  one line but adds an axiom of its own (`…._native.bv_decide.ax_1_5`), which rule 5 rejects;
  `bv_omega` and `grind` fail on it (`probe/Probe6.lean`). Q-24.
- Loops with `break`, `continue` or `return`: an early `return` over an array reduces to
  `List.find?` by `Array.forIn_toList` and one induction (`forIn_return_find`, proved). The nested
  loop of `IntervalSet.difference` is the hardest loop of the four areas.

**Area 1: interval sets.**
- Code: `Leangrep/RegexSyntax/Hir/Interval.lean`: `Interval.create`, `isContiguous`, `union`,
  `intersect`, `difference`; `IntervalSet.new`, `canonicalize`, `push`, `caseFoldSimple`, `union`,
  `intersect`, `difference`, `symmetricDifference`, `negate`; the two instances in `Hir.lean`
  (`ClassBytesRange` over `UInt8`, `ClassUnicodeRange` over `Char`).
- Callers: the translator (`Hir/Translate.lean`: every bracketed, Perl, ASCII and Unicode class;
  `&&`, `--`, `~~`; `-i`); `Unicode.gencat` (`Assigned`); `Hir.dot`; and **every search**:
  `GrepRegex.stripFromMatchAscii` takes the line terminator out of each class with `difference`
  and fails the pattern when `ranges.isEmpty`. Readers of the representation: `isAscii`,
  `minimumLen`, `maximumLen` (first and last range: sorted); `literal` (one range of one value:
  merged); `cByteClass` and `cUnicodeClass` (sparse transitions "never overlap": disjoint);
  `Utf8Compiler.add` (sorted, finding 3); the literal extractors and `GrepRegex/Ban.lean` (sums
  of `len`: ordered bounds).
- Invariants (definitions typechecked; table from the run, 20,000 sets a row):

  | Operation | Needs for the membership statement | Result |
  |---|---|---|
  | `new` | `start ≤ end` in every range | canonical |
  | `union`, `push`, `caseFoldSimple` | `start ≤ end` | canonical if the inputs are |
  | `intersect`, `difference`, `symmetricDifference` | sorted and disjoint | canonical if the inputs are |
  | `negate`, bytes | canonical | canonical |
  | `negate`, scalar values | canonical, and see below | sorted and disjoint; canonical unless the pair is present |

  Endpoints are closed. Adjacent ranges are merged by `u32` adjacency. Complement is within
  `UInt8`, or within scalar values (the `Char` instance steps over `D800..DFFF`). `folded = true`
  promises closure under case (it licenses `caseFoldSimple`'s early return); it held in every run.
- Primary statements (typechecked; run: 0 of 20,000 each):
  ```lean
  theorem memB_difference (a b : IntervalSet ClassBytesRange) (ha : SortedB a.ranges) (hb : SortedB b.ranges) (x : UInt8) :
      MemB (a.difference b).ranges x ↔ MemB a.ranges x ∧ ¬ MemB b.ranges x
  theorem memB_negate (a : IntervalSet ClassBytesRange) (ha : CanonB a.ranges) (x : UInt8) :
      MemB a.negate.ranges x ↔ ¬ MemB a.ranges x
  /-- What the code does, and rg 15.2.0 with it. `GapPair`: a range ending at U+D7FF directly
  followed by one starting at U+E000. -/
  theorem memU_negate (a : IntervalSet ClassUnicodeRange) (ha : CanonU a.ranges) (x : Char) :
      MemU a.negate.ranges x ↔
        ¬ MemU a.ranges x ∨ (GapPair a.ranges ∧ (x.toNat = 0xD7FF ∨ x.toNat = 0xE000))
  theorem canonB_ext (a b : Array ClassBytesRange) (ha : CanonB a) (hb : CanonB b)
      (h : ∀ x, MemB a x ↔ MemB b x) : a = b
  ```
  with `memB_new`, `canonB_new`, `memB_union`, `memB_intersect`, `memB_push`,
  `memB_caseFoldSimple`, the `canonB_*` twins, and the `Char` twins (`sortedU_negate` in place of
  a canonical result). `new`, `union`, `intersect`, `difference` and `push` all return sets with
  the pair, so it is reachable from ordinary class syntax; the run plants it in 2,855 of its
  20,000 sets, and those are exactly the sets `negate` gets wrong. `intersect` and `difference`
  stay right on the non-canonical results of such a negation, in either argument (0 of 2,855,
  four ways): that is the path of `stripFromMatchAscii` after a negated class.
- Smallest first theorem: `memB_negate` (three pushes and one `for` with no `break`: the fold
  pattern of P13.3), after the interval-level lemmas (`create`, `isContiguous`, `intersect`,
  `difference` on one pair of ranges: no loop, `simp` and `omega` once `lo`/`hi` are not
  `private`). Then `memU_negate`, then `difference` (on every search's path). Difficulty: small
  for `negate`; medium for `new` (swap `qsort` for `mergeSort`, same result: equal bounds make
  equal ranges) and `intersect`; large for `difference` (a loop inside a loop, three `break`s, a
  `continue`). About 9 to 12 sessions for all of it.
- Kind: correctness against an independent specification (membership in a set of `UInt8` or
  `Char`), with rg's negation written into the specification. Outside: which operations the
  translator applies to which syntax; the Unicode tables; Unicode case folding (table-driven).
- Optimization: `canonB_ext` is what turns "same members" into "same array", so a linear merge
  could replace `union`'s sort (`canonicalize (a ++ b)`), and `caseFoldSimple` could walk the
  folding table's keys (finding 7: 37 ms on one rare shape). **No benchmark case moves**: the
  class algebra is below the resolution of `start_unicode`'s profile. Uniqueness fails for scalar
  values (`D000..E005` and `D000..D7FF, E000..E005` have the same members), and the array matters
  there: the literal extractors sum `len`, which counts surrogates. Validation: suites
  `syntax-interval`, `syntax-hir` (`syntax.jsonl`), `syntax-unicode` (`unicode-class.jsonl`),
  `regex`; `start_unicode`, `start_unicode_casei`, `compile_words_*`.

**Area 2: UTF-8 sequences.**
- Code: `Leangrep/RegexSyntax/Utf8.lean`: `Utf8Sequences.new`, `next` (`partial`), `toArray`,
  `ScalarRange.split`/`encode`, `splitContinuation`, `Utf8Sequence.fromEncodedRange`/`matches`.
- Callers, and what each needs:
  - `cUnicodeClass` (forward NFA, `Compiler.lean:311`): the byte language **and** the order
    (finding 3). Neither alone is enough: an unordered generator with the right language would
    build a wrong automaton with no error.
  - `cUnicodeClassReverseWithSuffix` (reverse NFA, `:283`): the byte language, both directions.
    Order and duplicates change state numbers only (a class's branches exclude each other).
  - `GrepRegex.removeMatchingBytes` (`NonMatching.lean:28`): only that every byte of a member's
    encoding lies in some range (`byte_covered`). The set gates the searcher's fast line path; a
    byte removed without need costs speed, not correctness.
- Primary statements (typechecked; run on 4,620 ranges and 28,275 sequences around every encoding
  length border and the gap: 0 of 1,496,848 scalars, 0 of 402,235 corner byte strings, 0 of 4,620
  and 0 of 18,000 classes for the order):
  ```lean
  def Accepts (s : Utf8Sequence) (b : ByteArray) : Prop := s.len = b.size ∧ s.matches b = true
  theorem toArray_accepts_iff (lo hi : Char) (b : ByteArray) :
      (∃ s, s ∈ (Utf8Sequences.new lo hi).toArray.toList ∧ Accepts s b) ↔
        ∃ c : Char, lo ≤ c ∧ c ≤ hi ∧ b = enc c
  /-- What `Utf8Compiler.add` needs of `t` added after `p`. -/
  def Step (p t : Utf8Sequence) : Prop :=
    ∃ k, k < p.len ∧ k < t.len ∧ (∀ j, j < k → p.asSlice[j]! = t.asSlice[j]!) ∧
      p.asSlice[k]!.end < t.asSlice[k]!.start
  theorem classSequences_ordered (rs : Array ClassUnicodeRange) (h : SortedU rs) : Ordered (classSequences rs)
  ```
  No precondition on `lo` and `hi` (`lo > hi` gives no sequence and no scalar; run: 0 of 595). Surrogates: the
  bounds are `Char`s and `split` cuts the range at the gap, so no sequence accepts `ED A0..BF ..`.
  P13.16's `toArray_matches_iff` (a prefix of `bytes`) also holds (0 of 7,484,240) and follows
  from the exact form because UTF-8 is prefix-free.
- Smallest first theorem: `next` made total. Its measure is the sum over the stack of
  `4 * size - 1` for a valid range and 1 for an invalid one; each split needs the mask fact above.
  Then `toArray_ordered`, then the two directions. Difficulty: **large**, about 7 to 9 sessions:
  the language proof is arithmetic on 6-bit digits of `String.utf8EncodeChar` with no bit-vector
  decision procedure allowed (Q-24).
- Kind: correctness against an independent specification (Lean core's `String.utf8EncodeChar` is
  the definition of UTF-8 here). Outside: that `Utf8Compiler` builds the union of the sequences it
  is given (Daciuk's construction; needs a semantics of NFA states), the suffix cache, and the
  PikeVM. `classSequences_ordered` is the hypothesis that later theorem will need.
- Optimization: a generator that does not build an array of sequences from `List UInt8` pairs,
  proved equal to `toArray`. `toArray.go` is 300 of `start_unicode`'s 1,763 samples (17.0%
  inclusive; 60 ms against rg's 11), so the ceiling is about 10 ms, a hypothesis. It must return
  the same array in the same order: the forward compiler reads the order. Validation: suites
  `syntax-utf8`, `automata-nfa` (`nfa.jsonl` records each NFA state by state, so a change of
  order shows), `regex`; `start_unicode`, `start_unicode_casei`.

**Area 3: glob translation.**
- Representations: source `Array Token` (`Globset/Glob.lean`, from `Parser.parse`); target a
  regex **string** (`Tokens.toRegexWith`: `(?-u)`, optional `(?i)`, `^…$`), compiled by the whole
  regex stack (`newRegex`: bytes, dot matches `\n`, PikeVM only). A theorem about the translation
  therefore needs a semantics of the regex engine, which does not exist; PR-14 said so.
- Production path. Globs are built at two sites, both with `literalSeparator := true`:
  `GitignoreBuilder.addLine` (ignore files, `-g`, `--iglob`; `backslashEscape`, the builder's
  `caseInsensitive` and `allowUnclosedClass`) and `TypesBuilder.build` (`-t`, `-T`). They are
  matched at two sites, both through `GlobSet.matchesCandidate`: `Gitignore.matchedStripped` (the
  last index allowed on this kind of entry) and `Types.matched` (`.back?`, on the file name only).
  **No production code calls `isMatch`, `matchesAll` or a `GlobMatcher`.** So callers observe one
  thing: the largest matching index that passes a filter. They need neither the count nor
  duplicates; they need the indices complete and comparable.
- The semantics: `Matches : GlobOptions → List Token → List UInt8 → Prop` (typechecked; an
  inductive with one rule per token). Over **bytes**: `?` is one byte, a non-ASCII class bound
  contributes its UTF-8 bytes one by one, and case folding is ASCII. `*` and `?` do not match `/`
  under `literalSeparator`; a class does. `**/` at the start is "nothing, or anything ending in
  `/`"; `/**` at the end is "`/` then anything"; `/**/` is "`/`, or `/` anything `/`". An
  alternation is the union of its kept branches (`tokens_to_regex` drops a branch whose regex is
  empty unless `emptyAlternates`). Escapes are gone before this level: the parser makes them
  literals. Run: finding 4, in the two executable forms. What ties the inductive to a program
  is `matchesB_iff` (typechecked), part of the first milestone.
- Primary statement (typechecked; run as finding 4's whole-set comparison):
  ```lean
  /-- The link that stays tested: the glob's regex, run by the engine, decides `GlobMatches`. -/
  def RegexAgrees (g : Glob) : Prop :=
    ∀ re, newRegex g.re = .ok re → ∀ p : ByteArray, re.isMatch (.new p) = true ↔ GlobMatches g p
  theorem GlobSet.matchesCandidate_spec (globs : Array Glob) (set : GlobSet) (h : GlobSet.new globs = .ok set)
      (hre : ∀ i, i < globs.size → (MatchStrategy.new globs[i]! = .regex ∨
        ∃ e, MatchStrategy.new globs[i]! = .requiredExtension e) → RegexAgrees globs[i]!)
      (p : ByteArray) (hp : HasName p) :
      (∀ i, i ∈ (set.matchesCandidate (Candidate.fromBytes p)).toList ↔ i < globs.size ∧ GlobMatches globs[i]! p) ∧
      (set.matchesCandidate (Candidate.fromBytes p)).toList.Pairwise (· < ·)
  ```
  `HasName p`: `p` is empty or `Pathutil.fileName p` is some (not ending in `..`; the walker never
  asks about such a path, and Rust's strategies have the same gap). For a glob answered by the
  literal, basename, extension, prefix or suffix strategy the guarantee is unconditional; for a
  regex-strategy glob it is relative to `RegexAgrees`.
- First fragment, chosen from the call sites: `literalSeparator = true`, `caseInsensitive =
  false` (with `-i` forms every glob is a regex glob), tokens `literal`, `zeroOrMore`, `any`,
  `recursivePrefix`: every strategy and both new ones live there. Classes and alternations are in
  `Matches` from the start but no first theorem reasons about them.
- Per strategy (typechecked, run): `literal_spec`, `basenameLiteral_spec`, `ext_spec` and
  `requiredExt_spec` (necessary only), each from its extractor (`g.literal = some lit`, and so
  on); `prefix_spec` and `suffix_spec` (with its `component` form) from the strategy
  (`MatchStrategy.new g = .prefix pre`), because of finding 4; and `basenameTokens_spec`: a glob
  `**/rest` whose `rest` cannot cross a `/` matches `pre ++ base` exactly when `rest` matches
  `base` (0 of 31,901). `GlobSet.new` drops a strategy whose searcher is `none`; `RabinKarp.new`
  is `none` only for no needles or an empty one, and `Glob.prefix` and `Glob.suffix` never return
  an empty string (`prefix_ne_empty`, `suffix_ne_empty`), so the statement needs no hypothesis for it.
- What a specialized or batched strategy must show: its indices are exactly those with
  `GlobMatches`; then `matchesCandidate`'s sort and deduplication make the result independent of
  which strategy found an index (the suffix strategy's `component` form already files one index
  under two strategies).
- Kind: the strategies against an independent specification; the regex path equivalent to that
  specification only by test. Outside: `Parser.parse` (text to tokens: golden data and Rust's
  `syntax!` tests), `tokensToRegex`, the regex engine.
- Optimization (finding 6, and `walk/Proto.lean`): three strategies read off the tokens.
  `**/lit*` and `**/*lit` by `prefixIds`/`suffixIds` on the text after the last `/`
  (`basePrefix_spec`, `baseSuffix_spec`); `**/lit…` by `lit` at the start of a path component,
  confirmed by the glob's regex (`component_necessary`). Kernel on the 894 paths of the walk, same
  index arrays for every path: `w*` 725.9 to 0.26 ms, `*w` 1,272.7 to 0.27, `**/w/*.[ch]` 728.7 to
  0.54, the 600 together 2,762.1 to 0.64; on 151 rules that match 1,657 (rule, path) pairs, 538.6
  to 14.7 ms. Hypothesis for the case: 3.04 s to about 20 ms (`walk_ignore_strategies`, the same
  walk with no regex rule, is 22 ms). **These strategies are not Rust's** (rule 5). rg gets there
  with one multi-pattern regex and an overlapping search on its lazy DFA; the port has the lazy
  DFA but no overlapping search, and globset keeps it off because no cache is kept between paths.
  The route that is Rust's in spirit, the lazy DFA with one cache kept per glob (an `Api` change:
  the walk must carry the caches), was measured in the same prototype with the same answers: the
  600 rules in 313.0 ms on a first pass over the paths (a walk is one pass; 255.7 ms once the
  states exist), against 2,762.1 today and 0.64 for the strategies. It stays linear in the rules. Validation: suites `glob`,
  `gitignore`, `ignore-dir`, `walk`; `core-walk.sh`, `later-walk.sh`, `later-filter.sh`; `walk_*`,
  `tree_files`, `tree_type`.

**Area 4: gitignore matching.**
- Pure rule selection: `Gitignore.matchedStripped` (one file's rules), `Gitignore.matched`
  (`strip`, then it), `Override.matched` (inverted, with the unmatched-file rule),
  `Types.matched`, `Ignore.matchedIgnore` (sources and parents), `Ignore.matched`,
  `Ignore.matchedDirEntry` (hidden files). One production entry: `Walk.skipEntry` →
  `shouldSkipEntry` → `matchedDirEntry path isDir`. **The walk observes one bit** (`.ignore _`);
  the glob inside the match is read only by the `--debug` line.
- Which rule wins:
  - In one file: the last rule that matches and is allowed on this kind of entry (a rule ending in
    `/` only on directories). `!` makes it a whitelist. Proved (`matchedStripped_spec`), and as
    `lastRule` with no glob set in the statement (typechecked; run: 0 of 200,400, 55,742 with a
    deciding rule):
    ```lean
    def lastRule (rules : Array Gitignore.Glob) (M : Nat → Bool) (isDir : Bool) : Match Gitignore.Glob :=
      match (List.range rules.size).reverse.find? fun i => M i && (!rules[i]!.isOnlyDir || isDir) with
      | none => .none
      | some i => if rules[i]!.isWhitelist then .whitelist rules[i]! else .ignore rules[i]!
    theorem Gitignore.matchedStripped_lastRule (gi : Gitignore) (path : String) (isDir : Bool) (M : Nat → Bool)
        (hne : gi.isEmpty = false)
        (hmem : ∀ i, i ∈ (gi.set.matchesCandidate (.new path)).toList ↔ i < gi.globs.size ∧ M i = true)
        (hsorted : (gi.set.matchesCandidate (.new path)).toList.Pairwise (· < ·)) :
        gi.matchedStripped path isDir = lastRule gi.globs M isDir
    ```
  - Across sources (`matchedIgnore`): the first that decides, in the order custom ignore files
    (`.rgignore`), `.ignore`, `.gitignore`, `.git/info/exclude`, the global gitignore, `--ignore-file`
    files (the last given first); within a kind, the nearest directory first; the two git kinds
    stop at the first directory with a `.git` and apply only inside a repository unless
    `--no-require-git`.
  - Across kinds (`matched`; **proved**, `Ignore.matched_eq_combine`): an override decides alone;
    otherwise any "ignore" beats any "whitelist", ignore files before file types; of two
    whitelists the file type's is returned.
- Parent matching is not in the matcher: `matchedPathOrAnyParents` has no production caller. A file
  under an ignored directory is not listed because the walk does not descend
  (`skipCurrentDir`). That is a traversal property.
- Outside any of these theorems, for the CLI result: `isDir` is the entry's kind as the walk saw
  it (`lstat`, or `stat` with `-L`); the matcher stack holds the ignore files that were on disk
  when each directory was entered; paths are relative to the root as the walk builds them, never
  end in `..`, and lie under the matcher's root (`strip`); roots are never skipped; a `.git` is
  detected by a probe; `addLine`'s rewriting of a line (anchoring, the added `**/`, the trailing
  `/`, `\!`) is ripgrep's reading of gitignore(5), tested against Rust, not proved against git.
- Optimization: **rule selection is not in any profile.** `Ignore.accumulate` is 90 of
  `tree_files`' 438 samples (20.5% inclusive; 19 ms against 9), all of it inside the glob sets it
  calls. What `matchedStripped_lastRule` protects is the glob set's freedom: any glob set with the
  same ascending index list gives the same decision, so the strategies of area 3 cannot change
  which rule wins. Batching rules across directories is not proposed: each file's rules are
  matched against a differently stripped path.

**Ranking.** Sessions are estimates calibrated by the probes (a loop-free or early-`return`
function took minutes; nothing with a nested loop or bit masks was tried).

| | Correctness impact | Proof effort | Reuse | Measured performance leverage |
|---|---|---|---|---|
| 1. Glob sets and strategies | which files are searched; the fast paths answer most real rules | 11 to 14 sessions; first theorems small | `Matches` serves gitignore; `RegexAgrees` is where an engine semantics plugs in | `walk_ignore_rules` 3.04 s against 26 ms; 99% in three shapes; kernel 2,762 to 0.64 ms (313 with a kept lazy DFA) |
| 2. Interval sets | every class of every pattern, `difference` on every search; one upstream bug found, three printed statements false | 9 to 12 | supplies `SortedU` to area 2; base of any HIR semantics | none in the benchmark; 37 ms on one rare shape |
| 3. Gitignore rule selection | which files are searched, but thin without area 1 | 3 to 4; two theorems proved | needs area 1's index contract | none |
| 4. UTF-8 sequences | every non-ASCII class; replaces a dropped assert | 7 to 9, the hardest per line | needs area 2's `SortedU`; feeds a later NFA theorem | at most about 10 of `start_unicode`'s 60 ms |

Dependencies that are hypotheses of a statement: `classSequences_ordered` needs `SortedU`
(interval sets); `matchedStripped_lastRule` needs `hmem` and `hsorted` (`matchesCandidate_spec`);
`matchesCandidate_spec` needs `RegexAgrees` (tested) and, for the prefix and suffix strategies,
P13.5's `prefixIds`/`suffixIds`. Glob translation depends on interval sets only through the
regex engine, that is, inside `RegexAgrees`. Everything needs the library of P13.2.

**The best first correctness proof and the best first performance proof differ.**
- Correctness: interval sets, starting with `memB_negate` and `memU_negate`. It needs nothing
  else, and it is where a specification already caught the reference being wrong.
- Performance: the glob milestone below. It is also a correctness result (the specification is
  checked against Rust's answers, and it decides which files are searched).
- Start with the glob milestone: it closes the largest gap in the matrix, and the interval work
  loses nothing by waiting (its one surprise is recorded here, and Q-23 should be answered
  before `memU_negate` is fixed in a task). The two share no file and can run in parallel.

**First milestone: a glob's tokens have a meaning, and the basename strategies are right about it.**
- Where: `LeangrepProofs/Globset/Glob.lean`, namespace `Leangrep.Globset`, in the library P13.2
  creates (D-020 as amended: imports `Leangrep` only; Lean core is enough). Depends on P13.2.
- Statements (typechecked): `Matches` with `Contributes`, `Kept`, `ClassHas`, `foldByte`,
  `classItems`, `GlobMatches`, `litBytes`; `matchesB`, the same rules as a total program for
  token lists with no alternation, with `matchesB_iff : matchesB o ts w = true ↔ Matches o ts w`;
  and
  ```lean
  theorem literal_spec (g : Glob) (lit : String) (h : g.literal = some lit) (p : ByteArray) :
      GlobMatches g p ↔ p = lit.toUTF8
  theorem basenameTokens_spec (g : Glob) (rest : Array Token) (h : g.basenameTokens = some rest) (pre base : List UInt8)
      (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
      Matches g.opts g.tokens.toList (pre ++ base) ↔ Matches g.opts rest.toList base
  theorem basePrefix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
      (hz : rest.back? = some .zeroOrMore) (hl : litBytes rest.pop.toList = some lit)
      (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
      Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <+: base
  theorem baseSuffix_spec (g : Glob) (rest : Array Token) (lit : List UInt8) (h : g.basenameTokens = some rest)
      (hz : rest[0]? = some .zeroOrMore) (hl : litBytes (rest.extract 1 rest.size).toList = some lit)
      (pre base : List UInt8) (hbase : (47 : UInt8) ∉ base) (hpre : pre = [] ∨ pre.getLast? = some 47) :
      Matches g.opts g.tokens.toList (pre ++ base) ↔ lit <:+ base
  ```
- Lemmas in order: (1) one inversion lemma per token at the head of the list
  (`matches_nil_iff`, `matches_literal_cons_iff`, `matches_zeroOrMore_cons_iff`,
  `matches_any_cons_iff`, `matches_recursivePrefix_cons_iff`, and the three others), then
  `matchesB_iff` from them by induction on the tokens; (2) `matches_literals_iff`: a run of
  literals matches exactly its bytes; (3) `literalString_eq`: `literalString ts = some s` gives
  `litBytes ts.toList = some s.toUTF8.data.toList` (`String.toByteArray_push`); (4)
  `literal_spec`, the smallest theorem useful alone; (5) `no_sep_of_basenameTokens`: what `rest`
  matches holds no `/`; (6) `split_unique`: `pre ++ base = w ++ r`, with `base` and `r` free of
  `/` and `pre`, `w` empty or ending in `/`, gives `w = pre`; (7) `basenameTokens_spec`; (8)
  `basePrefix_spec`, `baseSuffix_spec`; (9) `basenameLiteral_spec` (needs `rfindByte` total).
- Port changes it needs: `private` off `literalString`; `Pathutil.rfindByte` as a total recursion
  (for step 9 only). Nothing else, and no behaviour changes.
- Done when: the theorems above are in the file as printed, each with its axiom guard showing at
  most `propext`, `Classical.choice`, `Quot.sound`; `lake build` and `scripts/lint.sh` pass; suite
  `glob` runs `matchesB` (the same text: `Tests` does not import the proof library, so the copy is
  checked by `diff`, not by proof) with 0 failures of at least 100,000 comparisons against
  `glob.jsonl` (its records without an alternation) and at least 1,000,000 against the regex, and
  the strategy claims with their two counts (with and without paths ending in `..`).
- After it, as separate tasks: the three strategies in `GlobSet` (code, then the bookkeeping
  proof against `matchesCandidate_spec`, which needs P13.5), with the benchmark gate on `walk_*`,
  `tree_files` and `tree_type`.
- What would change the order: Q-25 answered no leaves the milestone as correctness only and puts
  interval sets first; a measured case time over 60 ms after the strategies asks for a profile
  before the next one; Q-23 answered "fix it" makes `memU_negate` a change to the port with a
  recorded divergence, to be done before any proof about it.

**What needs the user's word** (rule 4 and Phase 13 rule 1): replacing the statements printed in
P13.15 and P13.16 by the corrected ones here, and the tasks that would follow (the milestone
before them, since it needs only P13.2); Q-23, Q-24 and Q-25.

### Open questions for the user

Format for a new one: `- **Q-<n> (<decision or file>).** The question, and what depends on
the answer.` Numbering continues from Q-74.

- **Q-19 (A-20, P11.17).** rg accepts `--hyperlink-format=default` (and the other aliases
  and formats) and prints exactly as without the flag when colour is off or no path is
  printed; the port rejects every value but the empty one and `none`. Should the port also
  accept those values when they would produce no hyperlink, or accept `default` always and
  print no link (a difference in coloured output only), or keep rejecting? Nothing waits on
  the answer.
- **Q-42 (A-40; D-014).** "macOS is a target": what does that cover? Until you say otherwise the session that plans the macOS tasks takes
  these defaults. (1) Machines: Apple silicon on GitHub's `macos-latest` runner; Intel Macs are not tested. (2) The oracle: rg 15.2.0 built
  for macOS, with `scripts/difftest.sh` made to run there (it uses `mv -T`, `timeout -k` and `/dev/full` today); a case that needs something
  macOS does not have is reported as skipped there, never dropped, and still runs on Linux. (3) File names that are not UTF-8: where the
  file system refuses the name (APFS, by the review's report), the checks that create one are reported as skipped; they still run on Linux.
  (4) Where the port reads `/proc` (arguments, environment and working directory by bytes, opening a path that is not UTF-8, a standard
  stream closed at start, `--sort modified` and `accessed`): each gets a macOS implementation or a recorded divergence, decided task by
  task; `--sort` first, because there a flag is rejected. (5) Releases: a macOS binary from `release.yml`. (6) Performance: no macOS bench;
  Phase 18's gates stay on the Linux machine they were measured on. Nothing waits on the answer: no macOS task is planned yet.
- **Q-43 (A-41; PLAN.md Phase 19, P19.8, P19.10, P19.11).** After Phase 19, five definitions are not `partial` but have no
  termination proof of their own. The PikeVM's `epsilonClosureExplore`, `epsilonClosure`, `nexts` and `searchLoop` are
  `partial_fixpoint`: they unfold, and a theorem about them proves only what holds when they return, so a faster PikeVM proved
  equal to them needs a measure of its own (every NFA state enters the sparse set at most once, and the stack shrinks while
  none enters: a lemma on `SparseSet.add` and the stack). `Globset.Parser.parse` is a `repeat`, which unfolds but whose
  termination is not proved. Two more terminate only by fuel, each with a `ponytail:` comment naming the upgrade:
  `Core.Flags.Parser.parse` (a weight on lexopt's state that falls with each argument) and `Hir.alternation` (a lemma that
  `concat` adds no node). Should these get measures now (one task each after P19.14; the PikeVM's is the largest, perhaps two
  sessions), or wait until a proof needs them? Nothing waits on the answer: Phase 19 runs as written.
Q-35 was settled for this phase in A-33.
Q-74, Q-75 and Q-78 were answered as A-59 (their text is this file at commit `92605a1`); Q-76 and Q-77 were rewritten there.
Q-77 was answered as A-60 (its text is this file at commit `c47cc15`).
Q-88 was answered as A-80 (its text is this file at commit `c510e2d`).
Q-89 and Q-90 were answered as A-83 (their text is this file at commit `e36430c`).
Q-91 and Q-92 were answered as A-85 (their text is this file at commit `5540a37`).
Q-76 was answered as A-62 (its text is this file at commit `5ff6807`).
Q-79 was answered as A-65 (its text is this file at commit `41cd8d5`).
Q-80 was answered as A-67 (its text is this file at commit `d6030d6`).
Q-82 was answered as A-70 (its text is this file at commit `65afcdc`).
Q-83 and Q-84 were answered as A-73 (their text is this file at commit `66d6ef5`; A-73 corrects Q-84's).
Q-81 and Q-85 were answered as A-75 (their text is this file at commit `ad7b8ff`).
Q-87 was answered as A-78 (its text is this file at commit `7d75c08`).
Q-95 and Q-96 were answered as A-99 (their text is this file at commit `0d6e68c`).
(Q-10 was answered as A-9, Q-12 as A-12 and A-13, Q-13 as A-13, Q-14 as A-15,
Q-16 as A-18; Q-11, Q-15, Q-17 and Q-18 as A-20; Q-20 as A-22; Q-21, Q-26 and Q-27 as A-26; Q-28 as A-27; Q-29 as A-28; Q-22 as A-24;
Q-23, Q-24 and Q-25 as A-25; Q-33, Q-36 and Q-37 as A-35; Q-41 as A-38; Q-44 as A-44 (its text is PR-28's and A-44's); Q-45 and Q-46 as A-46 (their text is this file at commit `e780601`); Q-47 to Q-53 as A-47 (their text is this file at commit `c837517`); Q-54 to Q-61 as A-48 (their text is this file at commit `aeb44c4`); Q-62 as A-49 (its text is PR-47's); Q-63 to Q-68 as A-50 (their text is this file at commit `faa7396`); Q-69 as A-51 (its text is PR-54's); Q-70 as A-52 (its text is PR-55's); Q-71 as A-56 (its text is PR-58's); Q-72 and Q-73 as A-58 (their text is PR-60's and PR-61's); Q-30, Q-31, Q-32, Q-34, Q-38, Q-39 and Q-40 as A-42:
their text is this file at commit `7f4ce99`, and PR-21, PR-22, PR-23, PR-26 and PR-27 hold the measurements behind five of them.)

### Proposals

Format for a new entry:

```
### PR-<n> <title>            (<date>, session <n>, status: proposed | accepted | rejected)
What I want to change, which decision or module it touches, why, and what it costs.
```

### PR-1 Drop `compile_non_binary_union` from the compiler's tests   (2026-11-18, session 25, status: rejected, replaced by A-9)

PLAN.md's P3.6 "done when" line listed `compile_non_binary_union`, a `compiler.rs` test that
compiles `[က 　]` with `reverse(true)` and `shrink(false)`. D-006 skips the
reverse NFA, and P3.6's own text says "forward only", so the line contradicts a binding
decision. Session 25 split P3.6 (rule 7): P3.6a, everything else on the line, is done; P3.6b
holds this one test and waits for this proposal.

**Outcome (A-9, session 28):** the tests are not dropped. They stay listed as skipped, and the
alternative below is ported after the MVP as PLAN.md P11.16.

- **Proposal:** list `compile_non_binary_union` (with the other two reverse tests,
  `compile_yes_reverse_unanchored_prefix_with_start_anchor` and
  `compile_no_reverse_unanchored_prefix_with_end_anchor`) as not ported because of D-006, and
  delete P3.6b. Nothing in the port compiles a reverse NFA: only the DFA strategies use one.
- **Alternative:** port the reverse path without shrinking: a `reverse` option, reversed
  concatenation and looks, `UnsupportedCaptures`, `c_unicode_class_reverse_with_suffix` and
  `Utf8SuffixMap` (the other half of `map.rs`; P3.8 ported only `Utf8BoundedMap`). About 130
  lines of Lean, never run by `leangrep`; the shrinking path (`range_trie.rs`) would stay skipped.
- Related, done in session 25 without a proposal: the same line's `compile_alternation`
  (`ab|cd`) needs `literal_trie.rs`, which PORT_MAP.md listed as skipped. No decision excludes
  it (D-013 names other fast paths), the "done when" line requires it, and it is the
  structure `rg -e a -e b` compiles to, so it was ported (PLAN.md P3.6a note).

### PR-2 `sinkImpl` asks for `Matcher.Captures Caps`   (2026-11-19, session 78, status: accepted, A-11)

`--replace` (P11.3) makes the standard sink read capture groups (`Replacer` in
`Printer/Util.lean`), which in Lean needs `[Matcher.Captures Caps]`. Rust gets it from the
trait (`type Captures: Captures`); the Lean `Matcher` class names `Caps` as an output parameter
without the bound, so code that reads captures asks for both instances, as `capturesIterAt` and
`replaceWithCapturesAt` already do. `Printer/Api.lean`'s `sinkImpl` promised a sink for any
`[Matcher M Caps MErr]`, which the standard sink could no longer keep.

- **Change:** one binder, `[Matcher.Captures Caps]`, in `sinkImpl`. Every matcher in the tree
  already has the instance (`RegexCaptures`, `NoCaptures`), so no caller changes. The summary
  sink does not use it.
- **Alternative not taken:** `class Matcher ... extends Matcher.Captures Caps`, Rust's exact
  shape. It changes the matcher crate's central class and its five instances, and gives a
  second path to the same instance. Later code reading captures (the JSON printer, P11.8)
  writes the second binder instead.

### PR-3 Grapheme clusters for `--max-columns-preview`   (2026-11-19, session 79, status: accepted, option A, by A-12)

**Outcome (A-12, session 80):** option A, and more than it proposed: the reader and the search
are ported as regex-automata's own modules in PLAN.md Phase 15 (`dfa/sparse.rs`,
`dfa/automaton.rs`, `dfa/search.rs`, under `Leangrep/RegexAutomata/Dfa/`, not a reader
inside `Leangrep/Bstr/`), and bstr's part is P15.5. Session 80 settled the two unknowns
below as far as they matter: the DFA has no rule GB9c, so it is not the rules of Unicode
15.1 or later (D-024); its Unicode version stays unknown, which only option B had to know.


`--max-columns-preview` prints the first `-M` grapheme clusters of a long line
(`standard.rs`, `write_exceeded_line`, through bstr's `grapheme_indices`). bstr finds a
cluster's end with a precompiled, minimised sparse DFA
(`bstr-1.13.0/src/unicode/fsm/grapheme_break_fwd.{littleendian,bigendian}.dfa`, 22 KB,
regex-automata's wire format, run anchored with `try_search_fwd`), and falls back to one
UTF-8 character when it finds none. The regex the DFA was built from is not in the crate,
so neither its Unicode version nor whether it has rule GB9c is known. PLAN.md P11.4 was split
(rule 7): P11.4a is done without the flag; P11.4b waits for this.

- **Option A, read bstr's DFA.** Port only what reading and running that one DFA needs:
  `dfa/sparse.rs`'s `from_bytes` (header, endianness, version, flags, transitions, start
  table, special states) and an anchored forward search, with bstr's `decode_grapheme`
  around it. The bytes are embedded as hex text decoded at first use (D-007). Exact by
  construction. It amends D-006 ("no DFAs") to "no DFA is built; one prebuilt DFA is read",
  and is perhaps 300 to 400 lines in `Leangrep/Bstr/`.
- **Option B, the UAX #29 rules.** Write GB1 to GB13 over the `grapheme_cluster_break` table
  and `Extended_Pictographic` from `Leangrep/RegexSyntax/UnicodeTables/` (Unicode 16, D-023).
  About 150 lines and no new data, but it may disagree with bstr's DFA on input that the
  Unicode versions or GB9c treat differently.
- Either way the check is the same: golden data from `bstr::ByteSlice::grapheme_indices` on a
  corpus covering every pair of break classes, produced by `tools/oracle` (bstr is already a
  dependency there), plus rg on the P11.4b cases.
- **Recommendation:** A. The flag's output is compared byte for byte with rg, and only A
  matches bstr by construction; B would need its differences recorded as a known divergence.


### PR-4 A clock for the printer's sinks   (2026-11-19, session 96, status: accepted, option A, A-15)

**Outcome (A-15, session 96):** option A. D-005 has the "Clock" bullet; PLAN.md P11.8a ports it.

`--stats` and `--json` report how long each search took. In Rust each sink sets
`start_time = Instant::now()` in `begin` and adds `start_time.elapsed()` to its `Stats` in
`finish` (`standard.rs:843`, `:858`; `summary.rs:704`, `:717`; `json.rs:804`, `:821`), and
the JSON sink writes that time into the `end` message it prints from `finish`. The printers
are pure core here (D-005): their sinks are instances of `Searcher.Sink S m` for every monad
(`Printer/Api.lean`, `sinkImpl`), and nothing in that monad can read a clock. PLAN.md P11.8a
and P11.8b need one.

- **Option A, a clock class (recommended).** `class MonadClock (m : Type → Type)` with
  `monoNanosNow : m Nat`, in the pure core (`Printer/Stats.lean`). The `IO` instance
  (`IO.monoNanosNow`) lives in a new `Printer/IO.lean`, which the IO fence allows; an `Id`
  instance returns 0, so the tests that run sinks in `Id` do not change. `sinkImpl` gains
  the binder `[MonadClock m]`, and the sinks read the clock in `begin` and `finish`, as
  Rust does. This is how D-005 already gives pure code the file system
  (`class Ignore.FileSystem m`, its `IO` instance in `Ignore/IO/Dir.lean`). Cost: one binder
  in `Printer/Api.lean`, a line in D-005, two small instances. Output is Rust's: each time is
  read where Rust reads it.
- **Option B, time measured by the I/O layer.** `Core/Search.lean` reads the clock around
  each search and adds the time to the `Stats` the sink returns. No change to `sinkImpl`, and
  right for `--stats`, but the JSON `end` message is written inside `finish`, where the time
  is still unknown: it would always say 0. The difftests normalise times and would not see
  it, so it would be a divergence nothing checks. Not recommended.
- **Option C, the time in `SinkFinish`.** The searcher reads the clock and hands the
  elapsed time to `finish`. That moves a printer concern into grep-searcher, changes
  `Searcher/Api.lean`'s `SinkFinish` (Rust's has only the byte count and the binary offset),
  and still needs a clock in the searcher's monad. Not recommended.
- Whichever is chosen, P11.8a also adds what `Printer/Api.lean`'s header already announces
  (a `stats` getter in `PrinterApi`), and P11.8b adds `json` to `Api` beside `standard` and
  `summary`, with the same `PrinterApi` shape: two additions this proposal asks for too.

### PR-5 A logging facade below the crates, for `--debug`   (2026-11-19, session 102, status: accepted, option A, A-20)

rg's `--debug` and `--trace` print through the `log` crate, which every ripgrep crate calls.
PLAN.md P11.12 ports only the `core` crate's lines (D-027): a `Core/Logger.lean` that the
other crates cannot import without depending on `core`. The most useful lines it leaves out
are the walker's (`ignore/src/walk.rs:1998`, `:2011`, `:2014`: why a file was skipped,
which `eprint_nothing_searched` tells users to look for with `--debug`).

- **Option A, a facade module (proposed).** A small module below every crate, for example
  `Leangrep/Log/IO.lean` (the IO fence of D-005 allows a file under an `IO/` directory),
  holding the level and `debug`/`trace` as `IO` functions; `Core/Logger.lean` sets the level
  and the format, and the IO modules of other crates log through it: `Ignore/IO/Walk.lean`
  (`skip_filesize`, `should_skip_entry`), `Ignore/IO/Gitignore.lean` (`gitignore.rs:409`),
  `Leangrep/Cli.lean` (`is_readable_stdin`, `cli/src/lib.rs:184-245`), `Searcher/IO.lean`
  (`searcher/mod.rs:697`, `:711`). The pure core still logs nothing. Cost: one module (not in
  CLAUDE.md's crate table, which would gain a row), about 15 call sites, no change to any
  `Api.lean`. It would be a task after P11.12, or part of P11.13.
- **Option B, as planned.** `core`'s lines only. stderr text is not compared (D-015), so no
  test tells the two apart.

### PR-6 File names and arguments that are not UTF-8   (2026-11-20, session 110, status: accepted, option A and part 2a, answered as A-18)

rg handles paths as `OsStr`, which on Unix is any byte string. The port's paths are `String`
(D-008), and Lean v4.35.0 gives no way to list or open a file whose name is not UTF-8 (D-028
has the measurements). P11.15 needs two choices: how to reach such files (part 1, which
touches the user's FFI policy) and how to carry their names through the port (part 2).

**Part 1: reaching the files.** Arguments need nothing new: `/proc/self/cmdline` holds them as
bytes (D-028), read with `IO.FS.readBinFile` like the other `/proc` files of D-014. Listing a
directory, opening, `stat`, `lstat` and `realpath` are the problem.

- **Option A, a C shim (recommended).** `c/leangrep_os.c` (new, about 100 lines): `readdir`
  returning each name as bytes with its `d_type`; `open` of a byte path returning a
  descriptor, which Lean then opens as `/proc/self/fd/<n>` with `IO.FS.Handle.mk` (checked:
  that works for `foo\xffbar`) before the shim closes it; `stat` and `lstat` returning the
  fields of `IO.FS.Metadata`; `realpath` returning bytes. `Leangrep/Os/IO.lean` (new) holds
  the `@[extern]` declarations and wrappers; a path without escapes (part 2) may keep using the
  standard library. Files: `lakefile.toml` becomes `lakefile.lean` (the TOML format cannot
  build C: D-028), with a `target` built by `buildO … "cc"` and an `extern_lib`;
  `scripts/lint.sh` (its `@[extern]` rule also allows `Leangrep/Os/IO.lean`); CLAUDE.md (the
  build needs a system C compiler with libc headers; `c/` in the layout); DECISIONS.md part 1
  (an exception for that one module, as the user's answer). The pure core is untouched, so
  Phase 13 is not affected. Upgrade path it opens: the walker's file types from `d_type`
  (PROGRESS.md "Performance notes").
- **Option B, subprocesses.** `Leangrep/Os/IO.lean` (new) runs `/usr/bin/find DIR -mindepth 1
  -maxdepth 1 -printf '%y %s %T@ %A@ %f\0'` when `readDir` gave a name with U+FFFD (a real
  U+FFFD also triggers it, harmlessly), and `/bin/sh -c` with every byte of the name
  octal-escaped to `cat`, `stat` or `realpath -z` such a file. No policy change, no build
  change (listing and reading were tested in session 110, `stat -c` and `realpath -z` were
  not). Costs: a process per such directory and per such file; `find`, `sh`, `cat`, `stat`
  and `realpath` must exist at those paths; a file read through a pipe, which Lean's
  `Handle.read` reads to the size asked like a file (`Searcher/IO.lean` header), so read sizes
  stay; the most code to get right.
- **Option C, unsupported.** No shim, no subprocess. `r210` and `notutf8` are listed as not
  applicable (D-008), SCOPE.md's row moves from later to skip tier. P11.15a (arguments) is still
  worth doing: it turns three silent differences into rg's own errors.

**Part 2: carrying the names.** Whichever of A or B:

- **2a, an escape inside `String` (recommended).** `Leangrep/Os.lean` (new, pure):
  `decode : ByteArray → String` keeps every valid UTF-8 scalar value except U+10FF80 to
  U+10FFFF, and writes each other byte `b` (every byte of an invalid sequence, and each of the
  four bytes of a scalar in that range) as the character U+10FF00 + `b`; `encode : String →
  ByteArray` maps U+10FF80 to U+10FFFF back to the byte and every other character to its
  UTF-8. So `encode (decode b) = b` for every byte string, `decode` is `String.fromUTF8` on
  every valid name without those 128 code points (noncharacters and private use), and `encode`
  distributes over `++`, so joining with `/` keeps working. Every place where Rust takes the
  bytes of an `OsStr` calls `encode`: the OS calls, `PrinterPath.new`, `Jsont.Data.ofPath`
  (text when `encode p` is valid UTF-8, else bytes, as `Data::from_path`), Globset's
  `Candidate.new`, the walker's name sort and `pathCmp`, and the `to_str` checks (`convert.str`,
  `convert.string`, the pattern in `hiargs.rs:1002`, the separators in `lowargs.rs`). Every
  place where bytes come from the OS calls `decode`: arguments, the environment variable
  `RIPGREP_CONFIG_PATH`, configuration lines, directory entries, `realpath`. No `Api.lean`
  changes, and output is exact. Lean-specific reason against Rust's structure (rule 5): Lean's
  `System.FilePath` and all its IO take `String`, so valid paths keep the standard library and
  no contract changes. D-008 is amended to say so.
- **2b, `ByteArray` paths.** Rust's structure: `Walkdir.DirEntry.path`, the `matched` of
  `Ignore/Dir.lean`, `Gitignore.lean`, `Overrides.lean`, `Types.lean`, the `FileSystem` class
  (`Ignore/Api.lean`), the walker's `DirEntry` (`Ignore/IO/Api.lean`), `sinkWithPath` of the
  three printers (`Printer/Api.lean`), `LowArgs.positional`, `Haystack`, `HiArgs`' paths. Three
  `Api.lean` files change, each a rule-4 redesign, and the work is about two sessions more than
  2a. Exact as well.

**What follows from the answer.** PLAN.md specifies P11.15a (arguments; the same under A, B
and C if 2a is accepted), P11.15b (the OS layer, A or B), P11.15c (paths given on the command
line, `r210`) and P11.15d (names read from directories, `notutf8`), or under C one task,
"P11.15 (option C)". Under 2b, P11.15c and P11.15d each split again (rule 7) before they start.

**Outcome (A-18, session 113):** accepted as proposed: part 1 option A (the C shim) and part 2
2a (an escape inside `String`). Options B and C and part 2b are rejected. P11.15a applied the
amendments to D-008 and to part 1's FFI policy; P11.15b to P11.15d are the tasks that follow.

### PR-7 Phase 12 measurement and acceptance criteria (2026-11-20, session 119, status: accepted, A-19)

- Keep session 118 as the historical baseline. Supplement it with a dense multiline count,
  a sparse miss, and output-heavy cases with controlled input sizes. A valid comparison
  requires matching output and exit status. A performance claim needs repeated timings and
  enough samples for the attribution. See PROGRESS.md session 119.
- Update the P12.2 to P12.8 criteria in PLAN.md. Keep the existing end-to-end speed floors
  for P12.2, P12.3, P12.5 and P12.6. Use allocation counts and call-site evidence for P12.2
  and P12.3, and an enabled/disabled comparison to isolate inner literals in P12.6. In
  P12.7, use absolute cost and an affected workload to select and assess each primitive
  before deciding whether it qualifies for the existing FFI policy.
- P12.5 uses the reference's scalar byte-set implementation alongside the one-needle
  and two- or three-byte strategies. The reference gates the scalar byte set behind the
  same feature as Teddy and Aho-Corasick. The port can enable the scalar choice separately.
  Require direct tests for `Pre` and confirm the resulting D-026 cases on the pinned rg.
- This proposal covers the plan and its checks. Changes to the matcher and engine contracts,
  the skipped strategies or the FFI policy have their own decision path.

### PR-8 Searcher haystack windows (2026-11-20, session 119, status: accepted, A-19)

`findByLineFast` and `MultiLine.find` materialize the remaining haystack on each call.
The latter copies the rest of the entire file for each match. Session 119's dense count
profile exercises that path without printer output proportional to the file.

- Prototype a bounded haystack view for the candidate-line and multiline search entry
  points. Preserve the existing whole-array entry points and let generic matchers use the
  copying fallback. Use a backing array plus the logical haystack boundaries and a search
  span. A search span on today's `Input` still exposes the backing array to look-around.
- Match offsets at the matcher boundary must agree with those from a materialized slice.
  Test fresh haystack anchors and word boundaries after a previous match (D-025), invalid
  UTF-8 at view edges, CRLF, binary detection and the offset translation through the sink.
  Measure the dense multiline and every-line cases before adding wider reader or sink
  changes. Cache reuse is a separate experiment.
- Done in P12.8b (session 129): the logical start only (`Input.haystackStart`), since both
  callers search to the end of the buffer; the end stays the backing array's.

### PR-9 A prefilter for several needles: aho-corasick's packed Rabin-Karp (2026-11-22, session 128, status: accepted, option A, A-20; done in session 145, P12.11)

D-013 skips Aho-Corasick and Teddy, so a regex whose prefix literals are several needles with
one longer than a byte (`foo|bar`, `-i foo`, `[abc][123]`) gets no prefilter and the PikeVM
scans every byte. Session 128 measured six such bench cases at 1.3 to 3.7 s, against 0.024 s
for one needle, with the PikeVM 95 to 99% of their samples (PLAN.md P12.11).

- **Option A (proposed).** Port aho-corasick 1.1.4's `packed/rabinkarp.rs` (95 code lines:
  rolling hash, 64 buckets, verify on hash hit; plus the `Patterns` it reads), which is the scalar fallback Teddy
  itself uses for short haystacks, as a new `Choice` in `Util/Prefilter.lean`, enabled where
  Rust's `Choice::new` would pick Teddy or Aho-Corasick. Same spans (leftmost-first over the
  needles, as `packed::Searcher` reports), `isFast` false as for the byte set. Pure Lean, no
  new crate tree beyond one module. Cost: one session (P12.11).
- **Why Rabin-Karp can work here.** Its window is the shortest needle. The extractor gives
  (session 128): `Utf8Sequences|LookMatcher|ByteClasses|SparseSet` 4 exact needles of 9 to 13
  bytes; `-i Utf8Sequences` 8 inexact needles of 4 bytes, which occur 2,188 times in the
  15.6 MB `one.txt` (one candidate per 7 KB); the `-i` alternation 34 inexact needles of 3
  bytes, 25,681 times (one per 600 bytes). Each candidate is confirmed by the PikeVM.
- **Option B.** Port the whole Aho-Corasick crate's NFA/DFA automaton (about 10,000 lines):
  also usable by globset's prefix and suffix strategies (P12.10), but several sessions.
- **Option C.** Keep D-013 as it is: these shapes stay PikeVM-bound.
- Touches D-013 (amended, not replaced) and `Util/Prefilter.lean`; no `Api.lean` changes.

### PR-10 Keep the parents' compiled matchers across roots (2026-11-22, session 128, status: accepted, A-20; done in P12.13, session 148)

ignore's `dir.rs` shares one map of compiled parent-directory matchers between every clone of
the root matcher, so `rg pat a/x a/y` reads and compiles `a`'s ignore files once. The port's
contract `DirApi.addParents` (`Leangrep/Ignore/Api.lean`) returns a new matcher and has no such
map (Performance note "Parent-matcher cache"). Session 128: with 42 roots, 52.8% of the walk is
`addParents` re-reading and re-compiling the same parents (`walk_many_roots` 0.080 s, rg
0.009 s; PLAN.md P12.13). The answers are unchanged either way.

- **Proposed.** Add the map to the walk's state and thread it through `addParents`
  (`DirApi.addParents` gains the map as argument and result). Cost: half a session.
- **Or** leave it: the cost is about 1 ms per root, visible only with many roots.

### PR-16 `Token`'s derived `==` is opaque: three printed theorems of P13.18 cannot be proved (2026-11-24, session 172, status: accepted, option A, A-26)

**Found while proving PLAN.md P13.18** (Phase 13 rule 2: stop and record). Not a wrong statement at
run time: `extractorTests` prints `#[5190, 5190, 224900] claims ... 0 wrong`, `walk_*` and the
differential tests agree with rg. The statements are **unprovable in Lean as the port is written**.

- **The cause.** `Token` (`Leangrep/Globset/Glob.lean`) has `deriving BEq` and contains
  `Array (Array Token)` (`alternates`). For a nested inductive Lean derives `BEq` as a recursive
  function it cannot unfold: `#print instBEqToken.beq` prints `opaque Leangrep.Globset.instBEqToken.beq :
  Token → Token → Bool`, `decide` on `(Token.zeroOrMore == Token.zeroOrMore) = true` fails with
  "reduction got stuck at instBEqToken.beq", and no lemma about it exists. Checked in a scratch
  file: `inductive Flat | a | b (n : Nat) deriving BEq` gets a defined `beq` (a `match`); `inductive
  Nest | a | b (xs : Array Nest) deriving BEq` and the doubly nested form get `opaque`.
- **Where the port uses it.** Every guard that compares a token: `Glob.ext` (lines 311, 313, 314),
  `Glob.suffix` (355, 361), `Glob.basenameTokens` (373), and the three new extractors of P13.18
  (`basenamePrefix` 393, `basenameSuffix` 401, `componentLiteral` 409). (`Glob.requiredExt`,
  `Glob.prefix` and `literalString` use `match`, and `Glob.literal` has no such guard.)
- **Why the statements are unprovable, not just hard.** `basenameTokens_spec`, `basePrefix_spec` and
  `baseSuffix_spec` (and P13.19's `basenamePrefix_spec`, `basenameSuffix_spec`) must conclude
  `g.tokens.toList = .recursivePrefix :: rest.toList` from `g.basenameTokens = some rest`. The only
  fact in `basenameTokens` about the first token is `(g.tokens[0]? == some .recursivePrefix) = true`.
  If the opaque function were the constant `true` (the logic does not forbid it), the tokens
  `#[.literal 'x', .literal 'a']` give `g.basenameTokens = some #[.literal 'a']`; with `pre = []`,
  `base = [97]` the left side of `basenameTokens_spec`, `Matches o [literal 'x', literal 'a'] [97]`,
  is false and the right side, `Matches o [literal 'a'] [97]`, is true. So nothing in `Matches`,
  `Kept`, `litBytes` or the loop's `match` can supply the missing fact. An added hypothesis on the
  theorems would not repair P13.19, which has `h : g.basenamePrefix = some lit` and no tokens in
  hand. `component_necessary` takes the token list as a hypothesis (`h : g.tokens.toList =
  .recursivePrefix :: run ++ more`) and does not use `==`: it is proved (session 172).
- **Option A (proposed).** Replace each `x == some .recursivePrefix` and `x == some .zeroOrMore` in
  `Glob.basenameTokens` and the three new extractors by the Boolean `matches` test (`x matches some
  Token.recursivePrefix`; the pattern needs the qualified name), which reduces to a `match`: a scratch file
  proves `(g.tokens[0]? matches some Token.recursivePrefix) = true → g.tokens[0]? = some Token.recursivePrefix`
  by `cases` and `simp`. Same behaviour, no new definition,
  no change to `Token`'s instances. Four to five lines in `Glob.lean`; then P13.18b is as printed
  (the printed statements need no change; the printed *code* of the three extractors changes in
  those guards, so this is a change of printed text, hence this proposal). Gate: `walk_ignore_rules
  walk_ignore_strategies tree_files`. Cost: under one session. `Glob.ext` and `Glob.suffix` stay
  as they are until a proof about them needs the change (none of P13.18 to P13.20 does).
- **Option B.** Give `Token` a hand-written `BEq` by structural recursion on the nested arrays, and
  prove it lawful. Fixes every use at once and keeps the printed code, but is a larger change to a
  type the whole globset uses, with a possible cost in `Glob.ext`/`suffix` speed, and needs a lawful
  proof for the nested case: more than a session.
- **Option C.** Drop the three theorems (and P13.19, P13.20). Then the strategies of A-25 have no
  proof, against the user's condition for them (A-25: proved before any search uses them).
- **Recommended:** A. Touches PLAN.md P13.18 (split: P13.18a done, P13.18b waits), P13.19 and P13.20
  (they depend on P13.18b); no `Api.lean`, no tier in SCOPE.md.

**Session 212: `Glob.ext` and `Glob.suffix`.** A-28 (the user's "You can use matches in Glob.ext and Glob.suffix") extends option A to them: P13.46 (three guards) and P13.49 (two) make the change.

### PR-17 `find_exact` and `find_sound_skip` need `hay.size < USize.size` and a Two-Way hypothesis (2026-11-24, session 173, status: accepted, option A, A-26)

**Found while doing PLAN.md P13.13** (rule 1: a printed statement may not be changed without a proposal). Not a false
statement: the run (below) has 0 mismatches. They are **not provable in Lean as printed**, for two separate reasons.

- **Evidence from the run (P13.13 step 1; `prefilterContracts`, `Tests/AutomataPrefilter.lean`).** The printed `OccursIn`,
  the right-hand side of `find_exact` (as `FindExactRhs`, the text after the `↔`, unchanged) and `find_sound_skip` were run on
  every `Choice` the suite builds, through `Choice.new` (hypothesis `hc`), fixed seeds, for every `sp` with `start ≤ size + 2`
  and `end - start ≤ 8` (plus `end` below `start`), and every `p ≤ size + 2` and `id`, with spans that start and end inside
  the haystack (5,400 of 7,200 per kind; 540 of 720 for the sixty-five-needle sets) and spans that do not (`end` past the
  haystack, `start > end`). `find_exact` comparisons (right side true) and `find_sound_skip` comparisons (vacuous), 0
  mismatches in every row: `memchr` 653,120 (1,788), 2,333 (62,979); `memchr2` 641,600 (2,590), 4,599 (123,721); `memchr3`
  653,440 (3,230), 7,079 (188,953); `memmem` 652,560 (888), 1,236 (64,020); `byteSet` 655,280 (3,847), 13,581 (353,411);
  `rabinKarp` 657,280 (1,744), 3,485 (225,827); `rabinKarp` with no skip table (65 to 70 needles) 169,760 (362), 10,492
  (1,136,084). So the statements are true of the program on the sets run, and the task found no counterexample.
- **Reason 1: `hay.size < USize.size`.** `Memchr.memchr` and its siblings go through `Memchr.findByte`, whose `else none` branch is
  the `-- unreachable` one (`stopU.toNat ≤ hay.size` fails only if `hay.size ≥ USize.size`). P13.9 proved every
  `memchr`-family theorem with `hsz : hay.size < USize.size` for this reason. `Choice.find_memchr_exact`, proved in P13.13, needs it
  too (via `memchr_eq_some_iff`), and so will `.memchr2` and `.memchr3`. `.byteSet`, `.rabinKarp` and `.memmem` need no `hsz`
  (`byteSetFind` and `findNaive` are `Nat` loops; `findAt` and `findAtSkip` do not mention it in P13.4 and P13.7's statements).
  The general theorem inherits it from the `.memchr` cases. It cannot be dropped: without it `find` on a hypothetical array
  of `2^64` bytes would be `none` for `.memchr`, and the statement says it finds the occurrence.
- **Reason 2: Two-Way.** `.memmem finder` runs `Finder.find`, Two-Way with the packed-pair prefilter. Its correctness is the
  critical factorization theorem, which PLAN.md "What the phase does not plan" excludes (weeks of work; `findNaive` is its test
  oracle). `Choice.find_exact` for `.memmem` follows from the hypothesis `finder.find hay start stop = memmem.findNaive hay
  finder.needle start stop` (P13.25), which the suite runs (94,648 comparisons over every memmem finder it builds, 0
  mismatches).
- **Option A (proposed).** Amend the two printed statements, in P13.26 and P13.27, which print the new text (the
  statements elaborate against the tree; the run is above): `find_exact` and `find_sound_skip` each get two hypotheses
  after their last one,
  ```lean
  (hsz : hay.size < USize.size)
  (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
    finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
  ```
  `hTW` is vacuous for every constructor but `.memmem`. (Both proofs use `hTW` only at `hay`, `span.start` and `span.end`, so
  a pointwise `finder.find hay span.start span.end = memmem.findNaive hay finder.needle span.start span.end` would suffice and
  is a weaker hypothesis; the all-`start`-and-`stop` form is the one the suite runs and the one P13.25 prints. The user may pick.) `find_sound_skip` is then a corollary of `find_exact` (the least
  start, then the least needle: P13.27), so only `find_exact` is proved per constructor. P13.13's printed text in PLAN.md
  stays as it is until the answer; then P13.26 and P13.27 replace it. Cost: P13.26 and P13.27 are each under a session once
  P13.22 to P13.25 are done. No `Api.lean`, no tier in SCOPE.md.
- **Option B.** Keep the printed statements and prove only the per-constructor theorems (P13.22 to P13.25 and
  `Choice.find_memchr_exact`): drop P13.26 and P13.27. The callers (`Meta.Pre.search`, the PikeVM, the lazy DFA) then use
  five theorems instead of one; nothing breaks, but the contract is not stated once.
- **Option C.** Prove Two-Way (reason 2) and keep only `hsz`. Weeks of work, and the proposal of PR-14 ranks it below
  what the phase already gets.
- **Recommended:** A. The P13.22 to P13.25, P13.28 and P13.29 tasks do not depend on the answer.

### PR-18 `canonicalize` sorts with `Array.qsort`, which has no lemmas: swap it for `Array.mergeSort`? (2026-11-24, session 184, status: accepted, option A, A-27)

**Found while writing PLAN.md P13.33** (the tasks after P13.16). Phase 13 rule 7 allows a port change of three kinds (a named
`partial def` made total, a `private` removed, new code a task prints); sorting with another function is none of them, and P13.15's
text says "do not rewrite a function to make its proof easier (rule 7)" and "propose the swap if the proof needs it". This is that
proposal, for the interval sets.

- **The cause.** `IntervalSet.canonicalize` (`Leangrep/RegexSyntax/Hir/Interval.lean`) is `if isCanonical ranges then ranges else
  (ranges.qsort Interval.lt).foldl ...`. Its result being canonical and having the input's members (what `new`, `union` and
  `caseFoldSimple` rely on: PLAN.md P13.33, P13.34, P13.40) needs that the sort returns a permutation of its input in
  non-decreasing order. Core has neither lemma for `Array.qsort` (checked in session 184: no `Array.qsort_perm`, no sortedness lemma, and
  nothing in `Init/Data/Array/QSort` but the definition). `Array.mergeSort` has `Array.mergeSort_perm` and `Array.pairwise_mergeSort`
  (which wants a transitive, total `le`; `Interval.lt` is strict, so the comparator is `fun a b => !Interval.lt b a`).
- **Evidence.** A scratch copy of `canonicalize` with the swap (`phase13-orca/p13.16/Canon.lean`, compiles) gives the same array as the
  port's on 40,000 random sets of up to six ranges of each type (bytes and scalar values, bounds from lists of borders and the surrogate
  gap), 0 differences. In theory the arrays are equal: two ranges with equal `(lo, hi)` are equal values for both range types, so any two
  correct sorts agree. The cost is a benchmark gate (`start_unicode start_unicode_casei start_literal`: `canonicalize` runs when a class is built).
- **Option A (proposed).** Make the one-line swap, in P13.33, with the gate. P13.33, P13.34 and P13.40 then proceed as written.
- **Option B.** Keep `qsort` and prove its permutation and sortedness properties by hand (a proof about core's `qpartition` and `qsort.sort`
  loops): a project of its own, several sessions, for a function core may change.
- **Option C.** Leave `canonicalize` unproved: `new`, `union` and `caseFoldSimple` get no theorem (P13.33, P13.34, P13.40 are dropped);
  `intersect`, `difference`, `negate` and `push` (P13.36 to P13.39) are unaffected, and so is the UTF-8 half.
- **Recommended:** A. Touches PLAN.md P13.33 (it waits), P13.34 and P13.40 (they need P13.33); no `Api.lean`, no tier in SCOPE.md.

**Session 195: the user's questions, and the coordinator's measurements.** The user's reply (A-26) did not answer Q-28; it asked:
"will this hinder performance in any way? what would it take to build the lemmas about Array.qsort instead of using Array.mergesort?"
PR-18 stayed `proposed` until A-27 (the user then chose option A, with a benchmark condition). The facts below were measured by the coordinator on 2026-11-24, tree `db032f8`, binary `cca58d3c`.

- **The two sorts in this toolchain (Lean v4.35.0).** `Array.qsort` (`Init/Data/Array/QSort/Basic.lean`) is total: `qpartition` with a loop,
  and `qsort.sort` by nested recursion over a `Vector`, in place by swaps; core has no lemma about it. `Array.mergeSort`
  (`Init/Data/Array/Sort/Basic.lean`) merges subarrays into new arrays; core has `Array.mergeSort_perm` and `Array.pairwise_mergeSort`
  (`Init/Data/Array/Sort/Lemmas.lean`). Rust's `IntervalSet::canonicalize` sorts with `slice::sort`, a stable merge-based sort.
- **Does the swap hinder performance? The sort alone: yes, 1.8 to 3.5 times slower per sort. In the binary: not measurably, and not
  expected to.** `canonicalize` with each (scratch program, 2 runs, same results): a union of two 700-range sets 0.14-0.15 ms with
  `qsort`, 0.27 ms with `mergeSort`; shuffled 10 ranges 0.35 µs against 1.1-1.2 µs; 100 ranges 5.0 µs against 17-18 µs; 1,000: 62 µs
  against 226-234 µs; 5,000: 0.36 ms against 1.34-1.39 ms. In the binary, `canonicalize`'s sort does not appear in the profiles of the
  Unicode start-up cases at all (0 of 1,154 samples over 20 runs of `start_unicode_casei`; 0 of 549 over 10 runs of `start_unicode`): it
  sorts only input that is not already canonical (`if isCanonical ranges then ranges else ...`), and the classes are small. The swap is
  not expected to move a benchmark case; P13.33's gate (`start_unicode start_unicode_casei start_literal`, the 8% rule) would check it.
- **What proving `Array.qsort` instead (option B) would take.** A permutation lemma (each swap of `qpartition.loop`); the partition
  invariant (the loop's doc comment states it); that `qsort.sort lo hi` permutes only `[lo, hi]` and leaves the rest; and sortedness of
  the two recursive halves joined at the pivot, for the strict order `Interval.lt`; all through nested well-founded recursion with
  auto-param bounds on a `Vector`. Estimated 2 to 4 sessions. And core may rewrite `qsort` again (it moved to `Vector` recently), which
  would break the proofs (Phase 13 rule 6: a proof that stops compiling is a failing test).
- **Option D (new): keep `qsort` and state the theorems relative to a tested hypothesis.** P13.33's, P13.34's and P13.40's theorems would
  assume "`qsort` with `Interval.lt` returns a sorted permutation of its input", as PR-17 did for Two-Way. No port change and no speed
  cost; the hypothesis is run by the suite, not proved. A statement change, so it needs the user's word like the others.
- **Recommended: unchanged, A.** The measured cost is outside every profile the project has, the gate checks it, and the proof is then
  three tasks as written. If the user prefers no slower sort at all, D keeps `qsort` and costs only a hypothesis; B is the expensive
  way to get the same statements unconditional.

### PR-19 `GlobSet.matchesCandidate` sorts with `Array.qsort`: swap it for `Array.mergeSort`? (2026-11-24, session 203, status: accepted, option A, A-28)

**Found while writing the tasks after PLAN.md P13.15** (P13.55). Phase 13 rule 7 does not list a change of sort, P13.15's text says "propose the
swap if the proof needs it", and A-27 accepted the swap for `IntervalSet.canonicalize` only. This is the same case for the glob set.

- **The cause.** `GlobSet.matchesCandidate` (`Leangrep/Globset.lean`) is `(strats.foldl (fun out s => s.matchesInto path out) #[]).qsort (· < ·)` followed by a
  fold that drops a repeat of the previous element. The primary theorem `GlobSet.matchesCandidate_spec` (P13.56) says the result has exactly the matching
  indices and is `Pairwise (· < ·)`; both halves need the sort to return a permutation of its input in non-decreasing order. Core has no lemma about
  `Array.qsort` (PR-18 checked: no `Array.qsort_perm`, no sortedness lemma). `Array.mergeSort` has `Array.mergeSort_perm` and `Array.pairwise_mergeSort`
  (for a transitive, total `le : α → α → Bool`; `fun a b => decide (a ≤ b)` on `Nat`).
- **The swap.** One word: `.qsort (· < ·)` becomes `.mergeSort (· ≤ ·)`; the fold after it is unchanged. On numbers the result is the same array:
  both sorts return the sorted multiset and equal numbers are equal values.
- **Evidence** (scratch worktree `/home/semar/.cache/leangrep-baselines/phase13-orca/p13.15/wt` at `af33e71` with the swap and the other port changes the tasks list;
  nothing in the checkout changed). `lake build` (436 jobs, `LeangrepProofs` included) passes; `lake test -- glob` 1,252 passed, `lake test -- gitignore` 245 passed
  (the suites before this session's additions), 0 failed. The sort and the dedup alone, on arrays built like `matchesInto`'s (two or three ascending runs
  appended; 64 arrays per size, 200,000 calls; `sortbench/SortBench.lean`): same result on every array; per call, `qsort` against `mergeSort`:
  n=1 38 against 54 ns, n=2 88 against 160, n=4 161 against 391, n=8 331 against 885, n=16 620 against 1,925, n=32 1,279 against 4,183, n=64 2,963 against
  9,147, n=256 13,034 against 40,181 (1.4 to 3.2 times slower; `uptime` load 5.0). In the binary (`scripts/bench.sh -n 5 -t 300`, base `dd08805e` then the
  scratch binary `2a11eeee`, one after the other, load 5.5; every case `ok`), best of five in ms, base then new: `tree_files` 17 then 18, `tree_files_pipe` 19 then 18,
  `tree_type` 36 then 37, `walk_many_roots` 21 then 20, `walk_ignore_rules` 45 then 44, `walk_ignore_strategies` 20 then 21, `walk_ignore_suffix` 20 then 21. Largest
  ratio 1.06 (one millisecond on a 17 ms case, the session-157 noise of one cell); the files are `bench-pr19.txt`. The same run carries the other port
  changes of P13.45 to P13.50 (a total `rfindByte`, `matches` guards in `Glob.ext` and `Glob.suffix`, two `private` removed), so it bounds the sum.
- **Why the cost is small.** The sort runs once per `matchesCandidate` call, that is once per (ignore file, path); the array holds the indices of the globs
  the strategies matched, a handful for the benchmark's rules. A difference of 0.1 to 0.5 microseconds per call times a few thousand calls is at most a
  millisecond in a 20 to 45 ms run; the table agrees.
- **Option A (proposed).** Make the swap in P13.55, with its gate (the seven `walk_*` and `tree_*` cases, the 8% rule). P13.55 and P13.56 then proceed as written.
- **Option B.** Keep `qsort` and prove its permutation and sortedness: several sessions (PR-18 estimates two to four), against a function core may rewrite.
- **Option C.** Leave the set's last theorem unproved: P13.55 and P13.56 are dropped. Everything before them stays: the extractors (P13.45 to P13.49), the
  tables and the strategies (P13.50 to P13.54) say what each strategy returns; `Gitignore.matchedStripped_lastRule` (done in P13.15) keeps its hypotheses `hmem`
  and `hsorted`, which stay tested (suite `glob`, `setspec`; suite `gitignore`, `precedence`).
- **Option D.** Keep `qsort` and state P13.56 relative to a tested hypothesis ("`qsort (· < ·)` of a list is a sorted permutation of it"), as PR-17 did for
  Two-Way. No port change; a statement change, which needs the user's word.
- **Recommended: A.** Touches PLAN.md P13.55 (it waits) and P13.56 (it needs P13.55); no `Api.lean`, no tier in SCOPE.md.

**Session 212: the answer.** The user accepted option A (A-28) "as long as it doesn't mess with performance", and asked for the change to come last and for a
before/after table with rg's and grep's performance. P13.55's gate is therefore the user's, as A-27's was for P13.33: every case of `scripts/bench.sh` with `-g -n 5`,
means compared with `mean_table.py`, the whole table shown to the user and kept in PROGRESS.md; slower beyond the 8% rule means option C.

### PR-20 Phase 18: where the port is still slow, and five ways to make it faster with a proof (2026-11-24, session 220, status: accepted, A-29; planned as PLAN.md Phase 18)

Asked by the user (the request is quoted in A-29): opportunities that increase performance while proving the implementation correct, three to
five of them, then questions. Investigation and design: no file under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `testdata/` or `c/` changed.
Tree `e40cf48`, binary sha256 `2ffda6f051baf479`, rg 15.2.0 `d006acfe51619144`. Profiles are gperftools' through `scripts/bench.sh -P 5`
unless a line says `perf`; a share is of that profile's samples and is an **upper bound** on a gain, a hypothesis: nothing was prototyped
but the bench cases of P18.1.

**Where the tree stands.** After Phase 13 the 47 cases of `scripts/bench.sh` are 3.57 times rg on the geometric mean (session 219). The
ratios above 5: `one_every_line` 22.5, `ml_dense_4m` 18.5, `one_dense_captures` 16.2, `out_invert_8m` 11.5, `one_invert` 11.0, `ml_dense_1m`
9.1, `compile_words_10k` 6.7, `one_needles_long` 6.4, `one_needles_dense` 5.9, `start_unicode` 5.3, `out_invert_2m` 5.2.

**What the measurements found.**
1. **One cost explains the largest gaps: a matching line, or a match, costs the port about 0.9 to 1.2 µs and rg 35 to 180 ns.**
   `one_every_line`: 704 ms over 797,435 lines is 0.88 µs a line, rg 0.04. `--count-matches e`: 902 ms over 746,226 matches is 1.2 µs, rg 0.04.
   `one_invert`: about 1 µs a printed line, rg 0.1. Shapes that no bench case covered, timed by hand and then as the cases of P18.1 (best of
   five, ms: rg, leangrep): `-c e` 12, 128; `--count-matches e` 29, 902; `-c -o '[A-Z]\w+'` 64, 1,133; `-c -v e` 18, 262. Also by hand:
   `-c '^'` 30, 728; `-c -U e` 12, 134; `-n ''` on the 2 MB slice 12, 113; `-c '[^\x00-\x7F]'` (222,922 lines) 32, 231.
2. **The cost has two halves, and the cases split by them.** The matcher's half, one engine entry per matching line: `findByLineFast` is 55.2%
   of `one_every_line` (3,601 samples). The sink's half, one sink call per line: `sinkMatched` is 88.7% of `one_invert` (4,009 samples), and
   32.5% of `one_every_line`. In both, the allocator is the largest flat cost (`lean_alloc_small_object_core`, `mi_free`, `lean_dec_ref_cold`,
   `mi_malloc`: 35 to 40% together).
3. **A 100-word `-F -f` list is slower than a 1,000-word one** (154 ms against 142; rg 32 and 48). Above 64 needles the packed searcher has
   no skip table and runs its byte-at-a-time rolling scan (89% of the 100-word search in `findFrom` and `checkBucket.go`, 151 samples), which
   is slower than the lazy DFA with no prefilter, the route the 1,000-word list takes. 10,000 words: 388 ms against 53, on the lazy DFA.
4. **`ByteSet.bits` is a 256-bit `Nat`**, a GMP number, where Rust has two `u128`; `ByteClassSet.setRange` is 26.5% of `start_unicode` (283
   samples; 25.8% of 1,080 in session 128), and 67 of the 68 samples in GMP and Lean's big-number functions are under it. Start-up grows with the copies of a Unicode class: `\w` 9.7 ms (rg 6.9), `\w{5}` 20.6 (4.7),
   `\w{25}` 56.7 (10.2). That fixed cost is inside every case with such a pattern (`one_no_literal` is 105 ms, `start_unicode` 59).
5. **`one_unicode_boundary` is the PikeVM**: 666 ms, against 77 with ASCII boundaries (`(?-u:\b)\w{12}(?-u:\b)`, the same 10,851 lines; rg
   145 and 31). The lazy DFA quits on a non-ASCII byte under a Unicode `\b`, 222,922 of the file's lines hold one, and the PikeVM is 90.0% of
   the case's 3,267 samples. When rg's lazy DFA quits, its fallback is the one-pass DFA, then the bounded backtracker if the span is short
   enough, then the PikeVM (`meta/strategy.rs:579`, `meta/wrappers.rs:180`); the port has only the PikeVM. Which of the three rg's time comes
   from was not measured: the Unicode boundaries cost rg 114 ms and the port 589.
6. **Two profile symbols are not what they say.** `_dl_mcount_wrapper@GLIBC_2.2.5` and `sem_trywait@GLIBC_2.2.5` in gperftools' reports are
   libc functions without an exported symbol (TESTING.md section 6 says so for `memcpy`); `perf` shows the same samples as addresses in
   `libc.so.6`. No share in this proposal is attributed to them. `perf record` ran in this session (TESTING.md section 6 says it could
   not open events on this machine; that has changed).

**The candidates.** Kind is one of: *licensed* (a theorem is what allows the faster code: it is proved equal to a specification already
proved about the old code), *guarded* (engineering; the theorem "new equals old" protects the rewrite), *correctness* (no speedup of its own).
The code, the sample counts, the target cases and what must keep compiling are in the brief of each step in PLAN.md Phase 18.

1. **The search entry** (guarded as variant A, licensed as variant B; P18.3). One entry into the regex engine per matching line passes
   through `Matcher`, `meta` and the lazy DFA's search and allocates about 43 objects (session 156). Variant A removes the allocations and keeps Rust's shape. Variant B is one
   loop per buffer that returns every candidate line: not Rust's structure and a new `Matcher` method. Its statement would be that the loop
   returns the lines the repeated calls return, in order; I expect it to need the cache-independence hypotheses the `meta` theorems already
   carry (`HypHalf`), which I did not check. Prerequisite for either: `fwdLoop` and `fwdAfter` are `partial`. Prior status: noted (PROGRESS.md,
   "No selective literal", items 2 and 4), never planned.
2. **The sink and printer path** (guarded; P18.2). `sinkMatched`, `callSink`, `StandardSink.matched`, `withWriter`, `writePrelude`,
   `DrainSink.step`. Nothing here is `partial`. `Sink` has no laws, so a statement is about the concrete sinks. Prior status: declined in
   Phase 13 (PR-14 candidate 6, "Without theorems": "engineering, not proofs"). What changed: these are now the largest ratios left, and the
   user allows engineering under a "new equals old" theorem (A-29, answer 1).
3. **Needle sets** (licensed; P18.4 and P18.6). Two cheap items: a `verify` loop proved equal to today's (`one_needles_long`: 52.8% of 430
   samples in `verify`), and no Rabin-Karp prefilter above 64 needles (finding 3). And a port of Aho-Corasick, which is what rg uses there:
   as a prefilter when Teddy does not apply (the DFA up to 500 needles, the contiguous NFA above) and as the whole strategy from 3,000
   literals. Its theorem is against `IsLeftmostFirst`, the specification `findAt_spec` already uses (P13.4), so the template of P13.6 to P13.8
   applies: port with tests and not used, theorem, switch. Toward Rust (it reverses D-013's skip). What stays tested: that the needles'
   leftmost-first occurrence is the regex's match (PR-14 candidate 1's remaining assumption). Prior status: the 64-needle fallback is noted
   (PROGRESS.md, "Several needles": "no benchmark case has more than 64 needles"); Aho-Corasick was skipped (D-013).
4. **Regex compile** (licensed; P18.5). `ByteSet` as fixed words with a lemma per operation that it is the `Nat` one (toward Rust), and a
   generator of UTF-8 sequences that builds no intermediate lists, proved equal to `toArray` (PR-15 area 2 named it, with a ceiling of about
   10 ms; P13.41 to P13.44 now exist). Prior status: noted (PROGRESS.md, "Unicode case folding of wide ranges", session 128: "Not planned").
5. **A semantics for the NFA, and the PikeVM proved against it** (correctness; not in this round, A-29 answer 2). It would turn `Hyp`,
   `HypHalf`, `HypIsMatch`, `HypSlots` and `RegexAgrees` from tested hypotheses into theorems, and it is what a proved backtracker
   (`nfa/thompson/backtrack.rs`, not started) or a faster PikeVM needs (finding 5). Weeks of work; Phase 13 left it out as "a project of its
   own". It is the next proof project. Starting references: lean-regex, a Lean 4 regex engine whose backtracker and PikeVM are proved against
   its own semantics (https://reservoir.lean-lang.org/@pandaman64/lean-regex; its DFA work is not done); Barrière, Deng and Pit-Claudel, "Formal
   Verification for JavaScript Regular Expressions: a Proven Semantics and its Applications" (2025, arXiv:2507.13091), which has a proof of
   the PikeVM in Rocq; "Lean Formalization of Extended Regular Expression Matching with Lookarounds" (Microsoft Research,
   https://www.microsoft.com/en-us/research/?p=1115526), for look-around. None was read beyond its abstract or README here: check before relying on one.

**Left out, and why.** The per-file cost of the `tree_*` cases (about 40 µs a file against rg's 11: `tree_literal` 41 ms where `one_literal`
is 11) is I/O outside the pure core, where a theorem says nothing. Proving Two-Way would remove `hTW` and move no case
(`TwoWay.findLarge` is 21.1% of `ml_dense_4m`, 1,417 samples; the rest of that case is the per-match path of candidate 2).
`compile_words_10k` (6.7x; `LiteralTrie.compile` 29.2% of 506 samples) has no candidate: P18.5's plan may weigh it.

**The baseline with the cases of P18.1**, from a scratch copy of `scripts/bench.sh` (PROGRESS.md session 220 has the table): 54 cases, 4.11
times rg on the geometric mean; the 47 earlier cases 3.61.

**What needed the user's word, and got it** (A-29): engineering under a "new equals old" theorem; branches for the steps (D-019); the
Aho-Corasick port (D-013); the gain rule; new bench cases. **What still needs it**: variant B of candidate 1 if Phase 18's rule 7 says so
(an `Api` change), and anything a step's plan finds that touches an `Api.lean`, the FFI policy or SCOPE.md.

### PR-21 The sink and printer path after P18.2: four candidates that are not planned (2026-11-25, session 221, status: answered, A-42: candidate 4 accepted, a prototype first; candidate 3 accepted, with the step of PR-25; candidates 1 and 2 rejected; none planned; A-75: candidate 2 accepted for a run event only, and candidate 4 taken into step 4's batched printing)

Found while planning P18.2 (A-30) and measured in that session's scratch worktree (PROGRESS.md session 221; binaries and outputs in
`/home/semar/.cache/leangrep-baselines/phase18-p18.2/`). None is in PLAN.md. Each needs something only the user can give, or a prototype that was
not built. Q-31 asks which to take up.

1. **The stdout block buffer** (`Leangrep/Cli/Wtr.lean`, `blockBuf`). An `IO.Ref` made by `initialize` is a persistent object, so the runtime marks
   every value stored in it as shared between threads (`lean_mark_mt` and `lean_st_ref_get` are in the profiles), and such a value is never updated
   in place: `blockBuf.modify (· ++ buf)` copies the pending block, up to 8 KiB, on every write. With the printer's attributes (session 221's
   variant c1: P18.2c's binary but for five attributes) `StandardStream.write` is 18.0% inclusive of `one_invert` (1,429 samples, 3 runs). The
   same build with every write handed to libc's buffer instead (a measurement, not a design):
   `one_invert` 481 to 449 ms (-6.7%), `out_invert_8m` 349 to 322 (-7.7%), `json_invert_2m` 168 to 160. Under rule 4's 8% on every case, so it is
   not a task by Phase 18's own rule. It is I/O, where "new equals old" cannot be stated, and it moves the write at which a broken pipe or a full
   disk surfaces (the header of `Wtr.lean` promises the write where rg sees it). A design would keep the block in a value the search owns, not in a
   global reference.
2. **`DrainSink` drains after every event** (`Leangrep/Core/Search.lean`). `DrainSink.step` is 26.0% inclusive of `one_invert` in the same
   profile, the 18.0% of candidate 1 inside it: every printed line is taken out of the printer and handed to the stream. Draining when the printer holds a block
   would remove most of both. It changes when output reaches stdout (a terminal must still see each line), and a search that fails part way would
   lose the lines not yet drained, because the sink is lost with the error (`CoreM`'s state). No theorem can be stated. Needs the user's word on
   that behaviour and a design that keeps the lines of a failed search.
3. **An end bound in `Input`, for `findIterAtInContext`'s haystack** (`Leangrep/Printer/Util.lean`). After P18.2d one copy of the buffer up to the
   line's end remains for every line whose matches are looked at: `bytes.extract 0 m.end`, Rust's `&bytes[..range.end]`, cut so that look-ahead
   cannot see the terminator. The copy goes only with a window that has an end, as P12.8b gave `Input` a start (`haystackStart`): a change to the
   regex engine's look-around and to `Matcher`'s `Api` (PROGRESS.md "Sub-slice copies" has named it since session 129). It is the same kind of work
   as P18.3, in the same files. P18.2d's gain (9 to 18% on five cases, from the other copy of the same bytes) is the size to expect.
4. **A byte-level fast path for `StandardSink.matched`** (the "stronger form" of session 220's brief for P18.2). After P18.2c a printed `-n -v`
   line still makes 24 small allocations (52 before the step): the `SinkMatch`, the `Sunk` with its copy of the line, the `StandardImpl`, the
   `PreludeWriter`, the decimal string and its bytes, and the results of `matched`, `withWriter` and `DrainSink.step`. A function that appends
   path, line number, separator and line to the writer directly, for the configuration with no colour, replacement, column, statistics or limit,
   proved equal to `matched` under that configuration, would skip most of them. Not prototyped, so its gain is not known; the proof unfolds
   `matched` through `recordMatches`, `replace`, `withWriter`, `sink`, `writeSearchPrelude`, `writePrelude` and `writeLine` under about ten
   hypotheses on the configuration.

**Recommendation.** Decide after P18.2e's table and after P18.3, which changes the same cases. Then: candidate 4 first if `one_invert` and
`out_invert_8m` are still above 5 times rg (it is pure and carries a theorem); candidate 3 with or after P18.3; candidates 1 and 2 together, as one
design for where the pending output lives, only with the user's word on the two behaviours they change.

### PR-22 The search entry after P18.3: what variant A leaves, and five candidates that are not planned (2026-11-25, session 222, status: answered, A-42: candidates 1 and 3 accepted (3: the C change to be confirmed when planned); candidate 2 accepted, after Phase 19; candidate 4 only after a prototype; candidate 5 is PR-25; none planned)

Found while planning P18.3 (A-31) and measured in that session's scratch worktree (PROGRESS.md session 222; binaries and outputs in
`/home/semar/.cache/leangrep-baselines/phase18-p18.3/`). None is in PLAN.md. Each needs something only the user can give (a structure or `Api`
change, C), or a proof that was not written. Q-32 asks which to take up.

**Where the entry stands.** On the tree with P18.2, a line that matches `-c ''` makes 40 small allocations and costs 0.62 µs (rg 0.04): 14 in the lazy
DFA's search, 5 in `meta` and grep-regex, 10 in `findByLineFast`, 11 in the rest of the round. P18.3a brings the lazy DFA's 14 to 10 (36.3 a line);
P18.3b, if the user has it built (Q-33), removes the closure and the tuples of the round's `for` loop (32.3). The allocator is still about half of the case's flat time afterwards (`perf`, the binary after
P18.3a: `lean_alloc_small_object_core` 17.6%, `mi_free` 16.5%, `lean_dec_ref_cold` 11.4%). Shares after P18.3a (`one_every_line`, 1,305 samples, 3
runs): the candidate search (`RegexMatcher.candidateLine` and below) 38.3% inclusive, of which the lazy DFA's `findFwdImp` 20.0% and `meta`'s wrappers
around it 12.6%; the searcher's own round (`findByLineFast` less the candidate search) 28.0%; the sink's half 24.3%.

1. **The lazy DFA's search progress as plain fields.** `Hybrid.Cache.progress` is an `Option SearchProgress`: `searchStart` allocates two cells for
   every search and `searchFinish` frees them. Rust writes two integers. Three fields in `Cache` (start, position and an active flag) could remove those
   cells. Use PR-24's decoding theorem and the existing `automata-hybrid` suite to guard the change.
2. **The forward loop without the `Scan` record and with the match kept unboxed.** `scanFwdFast` returns four values in a record (one allocation
   for each scan), and `fwdAfter` allocates a new `some (HalfMatch ..)` for each byte read in a match state: 12 allocations for one match of
   `[A-Z]\w+`, counted. Both go only with a loop of other parameters proved equal to `fwdLoop`, which is `partial` today. Making it total is not
   "the same body with `termination_by`": the measure needs `at < input.end` inside `fwdAfter` (a proof argument or a test) and a private lemma
   that a stopped scan's position is below `stop`. Then an induction over a mutual recursion in `LazyM`. Not prototyped as a whole. The one piece
   that was (the match's two cells reused in place) changed no count: the compiler merges the two branches back into one allocation.
3. **`memchr` and `memrchr` without an `Option`.** `Lines.locate` asks each once for every line located, and the C returns `Option Nat`: two
   allocations a line. A result that is a number (the size for "none") changes `c/leangrep_memchr.c` and the six signatures: Phase 18's rule 9 and
   the FFI policy (A-26) say ask first.
4. **`meta`'s wrappers.** `Core.searchHalf` reaches the forward lazy DFA through `withHybrid` and `Regex.onForward`, each a function of a closure
   (12.6% of the case, above). `@[inline]` on them makes things worse: the allocations of a line go from 40.5 to 43.6, because a `{ c with .. }`
   that is inlined is no longer updated in place. A version written out as `Regex.trySearch` is (the caches taken apart by pattern matching, no
   closure) would have to be a new definition proved equal to `Core.searchHalf`, which `HypHalf` and `Core.searchHalf_eq_nofail` name: its body
   must stay.
5. **Variant B, the batched candidate-line scan** (PR-20 candidate 1; Phase 18's rule 7, which P18.3c carries out as a proposal of its own). One
   loop for each buffer in place of one entry for each line. Holding the round and sink costs fixed, eliminating the measured candidate cost predicts roughly
   8 times rg. Measure the changed costs and prove equivalence through the stopping point (P18.3c). It changes `Matcher`'s `Api`.

**Recommendation.** Decide after P18.3c's table. Candidate 1 first if more of the entry is wanted (small, and it also serves the per-match searches
of `-o`, `--count-matches` on a regex and `--json`); candidate 2 only with a prototype that shows more than rule 4's 8% first; candidate 3 with the
user's word on the C; candidate 5 with measurements for the round and sink and P18.3c's prefix-equivalence contract.

### PR-23 Needle sets after P18.4: the brief's second item, measured and not planned, and two more candidates (2026-11-25, session 223, status: proposed)

Found while planning P18.4 (A-32) and measured in that session's scratch worktree (PROGRESS.md session 223; binaries and outputs in
`/home/semar/.cache/leangrep-baselines/phase18-p18.4/`). None is in PLAN.md. Q-34 asks about item 1; nothing waits for it.

1. **No Rabin-Karp prefilter above 64 needles** (the second item of P18.4's brief; A-29 answer 5). `Choice.rabinKarpNew` would return `none`
   when `Skip.new` gives no table, in place of a `.rabinKarp` that runs the rolling scan. The sets are 65 to 250 exact literals (PLAN.md
   P18.4, finding 4). Built and measured, best of seven, ms, `-c -F -f LIST one.txt` (rg; before; after): 101 words 31, 157, 57; 130 words
   32, 160, 58; 250 words 33, 193, 75. What it costs:
   - *Start-up.* The pattern was `meta`'s `Pre` and becomes `Core`: two NFAs, the PikeVM and the lazy DFA are built. The same lists on the
     empty file: 6.9 to 8.4 ms, 7.4 to 8.6, 8.1 to 11.3. `compile_words_100`: 8 to 10 ms (medians of 20 runs, three paired rounds), 24%,
     informational under the 30 ms baseline floor (A-34).
   - *D-026.* The NFA is built under `--regex-size-limit`: with `0`, `1K` or `10K` a list of 101 words searches on rg and before the change,
     and fails with exit 2 after it. The difference from rg that session 145 closed would be open for these sets.
   - *`-w`.* With look-around the set is `Core`'s prefilter, and under a Unicode word boundary it is what keeps the search off the PikeVM
     (the lazy DFA gives up at a byte that is not ASCII). `-c -w -F -f words100.txt one.txt`: rg 33 ms, before 198, after
     775. No bench case has this shape.
   - *Rule 1.* The change is not "new equals old". What was proved on the scratch tree: the new function is the old one's result kept only
     when it holds a table (`Choice.rabinKarpNew_eq_filter`), more than 64 needles give `none` (`Choice.rabinKarpNew_none`), and
     `Choice.find_exact` and `Choice.find_sound_skip` hold of the new `Choice.new` as stated. That the regex engine finds what the prefilter
     found is PR-20's tested hypothesis, not a theorem.
   Three forms. **As briefed**: all of the above. A draft of the task was written and run (the evidence directory's
   `plan/P18.4.v1-with-item2.md`: the port change, eight edits of the suite, 26 differential cases, the proofs; 441 jobs, 732,447 passed,
   2,864 differential cases). It is a draft, not a task: it names the tasks as they then were (P18.4b the item, P18.4c the merge), it appends
   the 26 cases that P18.4a now adds, and it ran on the first form of `verify`. A short planning session would have to redo it.
   **Narrower**: in `strategyNew`, build `Core` with no prefilter only for a pattern that would be `Pre` on a `.rabinKarp` without a table;
   a `-w` list then keeps its prefilter, the start-up cost and D-026 stay, and nothing equates the new strategy with the old. Not prototyped.
   **With D-026 kept closed**: either form, with the NFA size limit not applied to such a pattern (rg builds no NFA for it and applies
   none); a few lines more in `strategyNew`, not Rust's structure. Not prototyped. In every form it is an interim: rg's Teddy stops at 64
   needles too (`packed/teddy/builder.rs:113`), and what rg runs above them is Aho-Corasick, which P18.6 ports and which makes such a set a
   `Pre` with a fast search and no NFA.
2. **The candidates of the skip scan.** After P18.4a `one_needles_long` is 65 ms against rg's 13 and `one_needles_dense` 53 against
   11. The skip scan tests one byte of each window; a position that passes costs a call of `checkGroup` (or a window hash and
   `checkBucket`) and a call of `verify` for each needle of the group before a byte is compared (`findSkipFrom` 43.9% flat of 187 samples,
   `verify` 33.7%, `checkGroup` 11.8%). A second byte tested in the scan, or the pair of bytes as one table index, would remove most
   candidates for sets like these, whose bytes at the tested offset are common. It is a new scan with a new table, proved equal to `findAt`
   as `findAtSkip_eq` was; Rust's answer is Teddy, the same idea in SIMD. Not prototyped, so its gain is not known.
3. **The start-up of an alternation of literals.** Building `Core` for 101 words costs about 2 ms (`Core.new` 43.0% inclusive of
   `compile_words_100` with item 1's change, 179 samples in 40 runs; `Compiler.compile` 40.2%: `cAltIter` 22.9%, with
   `LiteralTrie.compile` 17.9% under it, and `Builder.build` 17.3%); the forward and the reverse NFA are both compiled. It is the cost of
   `compile_words_1k` (2.8 times rg) and `compile_words_10k` (7.4 times), and it is what item 1 adds. P18.5's brief already names
   `LiteralTrie.compile` for its plan to weigh.

Also measured, and closed: **the skip scan above 64 needles** (`Skip.new` without its bound; a `Pre` stays a `Pre`). 101 words 157 to 131 ms,
250 words 193 to 160, but 100 words of 9 bytes or more 154 to 320 (229 with P18.4a's loop): a long window is verified needle by needle at
about half of all positions, and session 158 found the form that verifies by hash at every length slow on long needles of common bytes (A-24).

**Recommendation.** Leave item 1 to P18.6: it buys one shape of pattern at the price of another and of a difference from rg, until the
round's last step replaces it. If P18.6 is dropped, reconsider the narrower form only with D-026 and the NFA resource bound both preserved. Item 3 into P18.5's
plan. Item 2 only with a prototype that shows more than rule 4's 8% on `one_needles_long` or `one_needles_dense`, and not before P18.6's plan
says what Aho-Corasick takes over.

### PR-24 Further Phase 18 optimizations and proof obligations (session 224, proposed)

1. **Skip a certified interval of needle starts.** For nonempty needles let `m` be their
   minimum length. Inspect byte `b` at `s + m - 1` inside the search window. A table entry
   `0 < d ≤ m` certifies that every needle lacks `b` at each offset in `[m-d, m)`. For
   every candidate start `q ∈ [s, s+d)`, the inspected byte would occur at one of those
   offsets. Hence the scan can advance by `d`. On zero use the existing ordered verifier,
   advancing one on failure. Prove the table invariant, bounded advance and equality with
   `findAt`, including mixed lengths, clamped stops, duplicates and leftmost-first ID ties.
   On the 15,593,146-byte benchmark corpus a scalar prototype for its two 60-byte needles
   probed 463,064 window ends and found all 1,238 overlapping occurrences. That experiment
   measures probes only. Time construction, real mixed needles, and dense near-misses that
   force a zero shift. Compare with P18.4a before deciding whether to pursue a Lean port.
2. **Count lines on the original matched range.** Clamp the end to the buffer and the start
   to that end. Prove that `mat.lines.count` equals `Lines.countRange` on these bounds plus
   one exactly when the range is nonempty and its final byte differs from the terminator.
   Use the size hypothesis of the existing count theorem. A nonempty range certified to be
   one complete line has count one. Start at the statistics branch of `SummarySink.matched`.
   Check empty and reversed ranges, consecutive terminators, CRLF, NUL, multiline matches and
   an unterminated last line. Measure dense match counting and statistics.
3. **Reuse a known line start.** If the candidate offset equals the cursor, lies strictly
   inside the buffer and is zero or follows the terminator, prove from `locate_zero_spec`
   that the located start is the cursor and the end is the usual forward terminator search.
   Preserve the EOF path. Measure guard frequency and total time on empty-pattern, dense
   nonempty and sparse searches before adding the branch.
4. **Decode flattened DFA progress.** Map inactive fields to `none` and active fields to
   `some ⟨start, pos⟩`. Prove that decoding commutes with initialization, start, update,
   finish, clear and reset, including accumulated `bytesSearched`. Clear rebases an active
   start to its current position. Check repeated clears and cache reuse and measure actual
   allocations before deciding on PR-22 item 1.
5. **Prove safety properties of the existing rewrites.** For searchers built by the supported
   constructors, prove that each reachable verifier call from rolling, skip and prefix/suffix
   paths has an in-range needle ID and `stop ≤ hay.size`; on the comparison branch also prove
   `pos + pat.size ≤ stop`. For the fast line loop, state the concrete matcher's candidate
   bounds and the cursor's line-boundary invariant. Show that every continuing round advances
   the cursor strictly or terminates, covering rejection, invert runs, EOF and slow-path
   transfer. These propositions complement the existing equalities to the old implementations.

### PR-25 Variant B: a stoppable batched candidate scan behind `Matcher`'s `Api` (2026-11-25, session 232, status: accepted in principle, A-35; obligation (c) may be weakened where it is measured to gain, A-60; the batched scan is Phase 21's step 2, with (c) kept exactly, A-65; planned as PLAN.md P21.4 to P21.9, A-66 and A-68)

Written by P18.3c as Phase 18 rule 7 requires: after the merge of P18.3 (binary `43538b2d89d10579`) `one_every_line` (`-c ''`, 797,435 matching lines) is
**13.277 times rg**: 441.9636 ms against rg's 33.2881 ms (the leangrep mean of the two B batches, ten samples; rg pooled over all four batches, twenty
samples, the convention of `mean-table.py`; rg over the A batches only gives 13.09, over the B batches only 13.47). PROGRESS.md session 232 has the table and
`/home/semar/orca/workspaces/leangrep/p18.3/.lake/p18.3/merge/` the raw logs, the profile and its files. **Nothing is built**: the proposal changes `Matcher`'s `Api`
(Phase 18 rule 7; CLAUDE.md rule 4), and Q-36 asks for the user's decision.

**What the profile says** (`scripts/bench.sh -P 3 one_every_line` on the merged binary, three runs, 1,277 samples; shares inclusive, by function, not by entry
point). The `matchByLineFast` loop 98.8%; `findByLineFast` 67.5%; `RegexMatcher.candidateLine` **40.9%** (`Meta.Core.searchHalf` 35.5%,
`withHybrid` 29.2%, `findFwdImp` 21.3%, `fwdLoop` 13.5%, `fwdAfter` 10.1%); `SummarySink.matched` 6.9%; `Lines.locate` 6.6%. Flat: the allocator
(`lean_alloc_small_object_core` 15.0%, `mi_free` 14.9%, `lean_dec_ref_cold` 10.0%) is about 40%. Session 222's profile of the tree after P18.3a had the candidate
search at 38.3%, the searcher's round at 28.0% and the sink's half at 24.3%.

**What the controls say** (pooled, merged binary; `scripts/bench.sh` has no `-c .` case on `one.txt`, so these two rows are the controls):
`ctl_short_lines` (`-c .` on 65,536 short lines) 45.118 ms, 5.8 times rg; `ctl_long_lines` (`-c .` on 256 long lines) 9.695 ms, 1.8 times rg;
`ctl_words_100_w` 197.786 ms, 5.6 times rg. The two `-c .` files are both 1 MiB and the pattern is the same: 256 matching lines cost 1.8 times rg and 65,536
cost 5.8, against `one_every_line`'s 13.3 for 797,435 (`-c ''`). So the cost follows the number of matching lines, not the bytes, and a nonempty pattern
(`.`) pays it too. Taking `ctl_long_lines`' 9.695 ms as the start-up and the rest as the per-line cost, `ctl_short_lines` is (45.118 - 9.695) / 65,536 = 0.54 µs a
line and `one_every_line` (441.964 - 9.695) / 797,435 = 0.54 µs a line: the same per-line cost (an estimate: the start-up of the two files is assumed equal).
That is the cost an entry for each line makes, and the one a batched scan would remove; a fix at the entry of the search is aimed at the right cost.

**The prediction, and its limit.** Remove the candidate search entirely and keep every other cost: 441.96 × (1 - 0.409) = 261 ms, **about 7.8, say 8, times rg**.
That holds only if the other costs stay fixed. They need not: a batched scan removes the per-line entry into the matcher (`callMatcher`, `withHybrid`, the
search progress, the window and its cell), but the candidate must still be delivered to the searcher and checked (`Lines.locate`'s two `Option`s, the `isMatch`
of a `.candidate`), the cache must still be threaded, and the sink's work is unchanged. Allocation and time across the searcher and the sink must be measured
(a counted-allocation run as in PR-22 and a profile of the prototype), not inferred. **Do not expect 8**: it is the bound for this change alone.

**The change** (a design to evaluate, not a task). Today `findByLineFast` makes one `Matcher.findCandidateLineWindow matcher buf pos cache` call for each
line, from `pos`, and returns the first confirmed line or the first candidate for which `isMatch` holds. Variant B adds a `Matcher` method that delivers
candidates in order to a fold and can be stopped by it:

```
-- a stoppable fold: the matcher calls `step` for each candidate (offset, kind) from `start`, in order,
-- and stops at the first `.stop`; it returns the accumulator, the cache as it was at the stop, and the first error.
scanCandidateLines : M → ByteArray → Nat → Cache → σ → (σ → Cache → LineMatchKind → Step σ) → Cache × Except Err σ
```

`Step σ` is `.continue σ` or `.stop σ`. The default body is a loop over the existing `findCandidateLineWindow` (so a matcher that does not override it, and
every test matcher, behaves as before); `RegexMatcher`'s version is the batched one: one search of the buffer that keeps the lazy DFA's cache and the
reverse-search state across candidates, instead of one entry for each line. `findByLineFast` becomes the fold whose `step` locates the line, calls
`isMatch` on a `.candidate` (the cache is passed through `step`), returns `.stop` with the line on a hit and `.continue` on a miss. `Lines.locate`'s
result and the `-m` and sink handling stay in the searcher, outside the fold.

**What must be proved or tested** (Phase 18 rule 1; a theorem in `LeangrepProofs` about the fold and its default body, plus a run-first check in a suite):
1. **Equivalence through the consumed prefix.** For every matcher, buffer, start, cache and `step`: the fold stopped after the n-th candidate equals the loop of
   `findCandidateLineWindow` calls (each from the end of the line of the one before, as `findByLineFast` does) stopped after the same n-th candidate, in
   (a) the candidates `step` saw, in order, (b) the accumulator, (c) **the cache at the stop** (not the cache after scanning the whole buffer: the searcher's
   next call must find what the per-line loop would have left), (d) **the first error**, with the candidates before it delivered and none after, and
   (e) the events the sink has emitted: the fold calls no sink, and the searcher's `step` does none, so the events are those of the loop; the theorem states it by naming the
   concrete instances (rule 1: a proof using sink behaviour names the instance).
2. **The switch to the slow search.** `matchByLineFast` returns `.switchToSlow` when `stopOnNonmatch` holds with a match already seen, before any scan; the fold
   must not scan (or must leave the cache as it was) in that case.
3. **The cases the equivalence must cover, each a test and an instance of the theorem**: a first-line hit under `-m1` followed by a matcher error (the hit is
   delivered, the error is not raised, and the cache is the one at the stop); a binary quit (the search stops as the searcher reports it after a candidate: the
   fold stops at that candidate and scans no further); a sink refusal (`sinkMatched` returns false: `matchByLineFast` returns `.stop`, the next candidate was not scanned); a dense buffer
   (every line a candidate, as in `one_every_line`); a buffer whose last line is unterminated; a `.confirmed` offset that lies beyond the buffer's end; the
   invert path (`matchByLineFastInvert`), which runs the same scan and needs the same prefix property.
4. **Bounded auxiliary storage.** The fold keeps one accumulator and the cache: no array of candidates. A candidate that `step` discards (a `.candidate` for which
   `isMatch` fails) is not stored anywhere, so the storage is independent of the number of discarded candidates (a buffer with 10^6 discarded candidates
   and one hit uses the same space as one with none). A batch that collects candidates into an array before delivering them is **not** this design (its space is
   linear in the discarded ones, and its work after a stop is wasted); if the batch size is bounded instead, the proof must say that the stop is still exact.

**Cost and risk.** One new `Matcher` method and its default body (an `Api` change, hence Q-36); a proof module about the fold in `LeangrepProofs`; a rewrite of
`findByLineFast`'s loop (which `matchByLineFastGo` of P18.3b, if built, calls); and the regex side, which is the larger half: `RegexMatcher.candidateLine`
rebuilt as a loop that does not re-enter `Meta.Core.searchHalf` for each line. Rule 4 of Phase 18 applies as usual: a gain of more than 8% on a named case
under the paired protocol, or the task is dropped. The user's earlier ruling (A-29 answer 3) named variant B as a fallback "if `one_every_line` is still above 5 times
rg"; it is (13.3).

**Alternatives that do not change the `Api`** are PR-22's candidates 1 to 4 (the lazy DFA's search progress as plain fields, the forward loop without the
`Scan` record, `memchr` without an `Option`, `meta`'s wrappers): none is measured to reach 5 times rg (PR-22 gives their counts, not a time for the case), and none is a stoppable scan; they are the
choice if the `Api` stays as it is. PR-24 items 3 and 4 are the guards for two of them.

### PR-26 Regex compile after P18.5: what the two tasks leave, and eight candidates that are not planned (2026-11-26, session 237, status: proposed; item 1 accepted for later, A-42, its guard not chosen; none planned)

Found while planning P18.5 (A-36) and measured in that session's scratch worktrees (PROGRESS.md session 237; profiles, binaries and outputs in
`/home/semar/.cache/leangrep-baselines/phase18-p18.5/`). None is in PLAN.md. Q-38 asks about item 1; nothing waits for it.

**Where the start-up stands.** `start_unicode` (`\w{5}\s+\w{5}\s+\w{5}\s+\w{5}\s+\w{5}` on an empty file) is 62.2 ms on `main` and 41.2 with
P18.5a and P18.5b (medians of 18 samples from one schedule of six batches, each started with a 1-minute load under 2 on a machine that other work was using); rg takes 12.2. The shares below are of that case with both tasks (binary `b23cc8cb6f8b2035`, 685 samples in 20 runs,
34 ms a run under the profiler), inclusive unless a line says flat. `Compiler.compile` is 72.1% (both NFAs), `cUnicodeClass` 60.3%.

1. **The Unicode tables are decoded a whole file at a time** (`lean_obj_once_cold` 14.9%; `UnicodeTables.whiteSpace` alone 10.8%, 74 samples, 3.7 ms a
   run). A table is an embedded text decoded at first use (D-007). `whiteSpace` is `byName propertyBool.get "White_Space"`, and `propertyBool` is
   `rangeModule` of `property_bool.txt`: 119 KB split into lines and fields (`String.splitOn`, 50 samples), every section parsed, to return one
   table of ten ranges. The AST parser's `isWhitespace` forces it for every `{n}` (it skips blanks around the number), and `\s` needs the table
   itself. A decoder that finds one section and parses only that would remove nearly all of the 10.8%; other files are read the same way
   (`general_category.txt` 67 KB for `\pL` or `\d`). Rule 1 is the difficulty: "new equals old" would be a theorem about `String.splitOn`, which
   core has no lemmas for, and about `Array.binSearch` on the section names, which is the linear search only if the embedded names are sorted, a
   fact about data that a theorem can only assume. What does check a decoder today is the suite `syntax-unicode`, which compares every table
   with the generator's manifest. Not prototyped. The largest single cost left.
2. **The forward class compiler** (`Utf8Compiler.add` 20.7%). For each sequence `add` builds `ranges.zip self.uncompiled` and takes a prefix of it
   only to count (`Array.zip` and `takeWhile`: 39 samples, 5.7%); `compileFrom` (7.2%) pops, hashes and looks up one node at a time in a `while`
   loop, which no proof can unfold as it stands (Phase 13, "Proof patterns", lists it: it must become a recursion first, a port change); `addSuffix`
   4.5%. A counting loop for the prefix, proved equal to the `zip` form, is small and under rule 4's bar alone.
3. **The reverse class compiler** (`cUnicodeClassReverseWithSuffix` 32.0%). For every byte range of every sequence: a key, its hash, a lookup, and on
   a miss a range state, a patch and a store (`Builder.patch` 43 samples, `cRange` 23, `Builder.add` 22, `Utf8SuffixMap.get` 11, the loop body itself
   24 flat). Each `BuilderM` call returns a pair in an `Except`. No single function to rewrite; `@[inline]` on the small ones (as P18.2a and P18.3a
   did elsewhere) was not tried.
4. **A class compiled once for all its copies** (the brief's first item to weigh: `\w{5}` is five compilations of `\w`, in Rust too). Not possible as
   a copy with shifted state IDs: `Utf8BoundedMap` (10,000 slots) and `Utf8SuffixMap` (1,000) hash the IDs of the states a transition points to,
   so the same class at other IDs collides and evicts differently and may share other states; the NFA is recorded state by state (`nfa.jsonl`) and
   must be rg's. A copy would be right only where no eviction happens, which is a property of each class and each position. Closed.
5. **`LiteralTrie.compile`** (38.2% of `compile_words_10k` with P18.5b, 615 of 1,608 samples; `LiteralTrie.add` 19.5%, `Builder.build` 15.4%). That
   case is 112.6 ms on `main` and 87.0 with both tasks (17.0 for rg). `compile` is a depth-first traversal in a `repeat` loop over a stack of
   frames, each holding a copy of its trie state; `add` inserts into a state's transition array through `Array.modify`. A `repeat` does not unfold,
   so a rewrite could not be proved equal to it without first making it a recursion. And rg does not run this code for such a list: from 3,000
   literals Aho-Corasick is the whole strategy and no NFA is built (`meta/literal.rs:76`), which is P18.6. For P18.6's plan to weigh; not here.
6. **grep-regex's `removeMatchingBytes`** (7.3%; `Matcher.ByteSet.removeAll` 40 samples of it). grep-matcher's `ByteSet` is an `Array UInt64`, whose
   elements are boxed, and `removeAll` clears a range one byte at a time through `Array.modify`, for every byte range of every sequence of every
   class. Four `UInt64` fields, as P18.5b gives the other `ByteSet`, and a range cleared a word at a time would take most of it; it is its own
   type in `Leangrep/Matcher.lean` with Rust's layout (`[u64; 4]`), and alone it is under rule 4's bar on every case.
7. **`isWhitespace` asks the table for an ASCII character.** A pattern with `{n}` and no `\s` (`\w{5}`: 20.6 ms against rg's 4.7 in session 220) pays
   item 1's decode only for the parser's test of the characters around the number. A test of the six ASCII blanks before the table would skip it;
   that the two agree on ASCII is again a fact about the embedded table. No bench case has that shape (`start_unicode` has `\s`), so rule 4 has
   no target for it. Not timed in this session.

8. **The multi-line cases after P18.5b.** The four-word `ByteSet` leaves `ml_dense_1m` and `ml_dense_4m` about 5% slower with fewer instructions
   (PLAN.md P18.5, finding 8: 118.0 against 124.1 million cycles, 405.1 against 403.7 million instructions; a `perf` profile of each binary did
   not isolate one function). If P18.5c's table shows it, the per-match path of the multi-line search (`MultiLine.sink`, `Choice.find`,
   `Input.new`, `Match.new`: the allocator is a quarter of that case) is where to look, and it is PR-21's and PR-22's ground, not this step's.

Also seen, and not a candidate: the allocator is 30.9% flat of that profile (`mi_free` 11.2%, `lean_alloc_small_object_core` 10.7%,
`lean_dec_ref_cold` 9.1%), spread over every function above; `Builder.build` is 9.8% once `setRange` is gone (`NFA.add` 4.5%, `NFA.remap` and the
`remap` of each state the rest).

**Recommendation.** Decide after P18.5c's table. Item 1 first, if the user says how rule 1 reads for a decoder of embedded data (Q-38): it is the
only item above rule 4's bar on its own. Items 2 and 3 together only with a prototype that shows more than 8% on `start_unicode`, and item 2's
`compileFrom` only as a recursion with its theorem. Item 5 into P18.6's plan. Items 6 and 7 are small and would ride with item 1 or not at all.
Item 8 is a reading to keep an eye on, not work to plan.

### PR-27 Needle sets after P18.6: what the step leaves, and six candidates that are not planned (2026-11-26, session 242, status: proposed; item 1 "probably", later, A-42; none planned)

Found while planning P18.6 (A-37) and measured on that session's prototype (PROGRESS.md session 242; binaries, probes and outputs in
`/home/semar/.cache/leangrep-baselines/phase18-p18.6/`). None is in PLAN.md. Q-40 asks about items 1 and 4; nothing waits for it.

1. **The contiguous NFA** (`aho-corasick-1.1.4/src/nfa/contiguous.rs`, 1,141 lines). rg searches it above 500 needles; the port searches the
   noncontiguous NFA there (P18.6, finding 3). On `one_words_10k` after the step the automaton's walk is about 155 ms of a 192 ms run
   (`nextStateGo` 46.5% of the profile: a state object and a transition object read for each byte below the dense levels). A DFA for the
   same 10,000 words searched in 83 ms, built in 291 ms (the builder's first form) and took 78 MB: no automaton searches faster, so the
   contiguous NFA, one array of numbers with a failure walk, would save something under 70 ms of that one case. Its proof is one task of
   P18.6g's kind: its transition is the noncontiguous NFA's, then `Sem`. Toward Rust.
2. **The noncontiguous NFA's states as parallel arrays.** The same cost from the other side: `states` is an array of objects and each
   state's transitions another array of objects. Arrays of numbers (one for `fail`, one for the dense offset, one for the transitions) would
   make the walk three reads. Not Rust's layout, and the fields are what P18.6c to P18.6f are stated over. Not prototyped.
3. **The DFA's loop on machine words with unchecked reads.** `findFwdGo` on the DFA is 2.8 ns a byte (`one_words_100`: 69% of the case);
   rg's whole run is 1.7 ns a byte. The loop reads the haystack, the class table and the transition table with checked `Nat` indices, as
   `scanFwdFast` does (P13.32). Unchecked reads need a proof, kept in the DFA, that every entry of the table is a state's row; the specialised
   search would be proved equal to `tryFindFwd`. Not prototyped; a third of `one_words_100` at most.
4. **`StartKind::Both`: the anchored automaton.** rg builds both start states; the port answers an anchored search of a needle set with the
   packed Rabin-Karp's `matchAt` (finding 4). Porting `finish_build_both_starts` doubles the DFA and adds an anchored `Sem`. No search of
   ripgrep reaches it, so no case would move; it would be for fidelity alone.
5. **Teddy** (PR-23 item 2 has the measurement): 64 needles or fewer keep the skip scan. `one_needles_dense` is 4.6 times rg and
   `one_needles_long` 4.5. SIMD is out by Phase 18 rule 9; a second byte in the scan is PR-23's proposal.
6. **The rest of the crate**: `MatchKind::Standard` and `LeftmostLongest`, the overlapping, stream and iterator searches, `earliest`,
   `ascii_case_insensitive`, the crate's own prefilters, `memory_usage`. regex-automata calls none of them. globset's prefix and suffix
   strategies could run on an overlapping search of the automaton, as in Rust, in place of `prefixIds` and `suffixIds` (P12.10b): the same
   sets of indices, and `walk_ignore_suffix` is 2.0 times rg on a case of under 30 ms.

**Recommendation.** None in this round. Item 1 is the only one with a measured ceiling worth a step, and it is one case; ask for it with
Q-40 if `one_words_10k` matters more than the others still above 5 times rg after the step (PLAN.md P18.6j lists them, with a profile each).

### PR-28 A dense DFA in `meta` for small regexes: measured, and not planned (2026-11-27, session 256 continued, status: measured; wanted by the user and not planned until it is fast, A-44: PLAN.md NP-6)

Asked by the user (A-43: "lets make a plan for Item 2"). Item 2 of the session's survey of what rg has and the port lacks: rg gives a
regex whose NFA has at most 1,000 states a fully built (dense) DFA when each of its two DFAs fits a quarter of 1 MiB, and then builds no
lazy DFA (`ripgrep/crates/regex/src/config.rs:253-254`; `regex-automata-0.4.15/src/meta/wrappers.rs`, `DFAEngine::new`;
`src/meta/strategy.rs:521-531`). The port gives those regexes the lazy DFA (D-031); its dense DFA is ported (Phase 16) and `meta` does
not use it. The reason to look: a dense search has no cache to thread, so one entry into the engine might cost less, and the entry is
what the cases above 5 times rg pay (PLAN.md "Needs planning"). The planning session measured first (A-43), and by Phase 18's rules 3
and 4 the measurement does not support a step. **Nothing in the repository changed and no task is written.** Evidence:
`/home/semar/.cache/leangrep-baselines/dense-meta-probe/` (`Probe.lean`, `probe1.txt`, `probe2.txt`, `commit.txt`), a scratch program
linked against the objects of the main checkout at `7210a26` (the port's code is `193d922`'s, with the uncommitted rename in `RabinKarp.lean`).

**What was run.** For 15 patterns, each built as grep-regex builds it (`RegexMatcherBuilder`, line terminator `\n`): the NFA's states;
the build of `DFAEngine::new` on the port's `Dense.Builder`, with the limits grep-regex sets (1,000 states; 1 MiB, a quarter for each
DFA) and without the prefilter, which the port's dense search cannot use; and a loop that counts the matching lines of `one.txt`
(15,593,146 bytes) with one call of the engine for each matching line, from the end of the line before, as the searcher's fast path
calls it: `Meta.Regex.searchHalfWith` (today: the lazy DFA) against `Dfa.Automaton.trySearchFwd` on the dense forward DFA, a quit
falling back to the first. The best of three, in two runs; the load was 1.9 to 2.4, so the times are estimates (the two runs agree
within 5%). The line counts agree in every row.

| Pattern | NFA states | Dense DFA under grep-regex's limits | Count loop, lazy | Count loop, dense |
|---|---:|---|---:|---:|
| `''` (`one_every_line`) | 5 | 5 and 4 states, 248 bytes, 0.1 ms | 174 to 177 ms | 133 ms |
| `.` (`ctl_short_lines`, here on `one.txt`) | 13 | 21 and 10 states, 0.5 ms | 150 to 156 | 150 to 154 |
| `[A-Z]+Error` | 12 | 17 and 11 states, 0.3 ms | 24.8 | 427 |
| `\p{Greek}` | 27 | 49 and 36 states, 21,936 bytes, 4.6 ms | 26 to 28 | 415 |
| `[a-z]+_[a-z]+\(` | 11 | 13 and 9 states, 0.3 ms | 31 | 444 |
| `(f)n\b` (a prefilter) | 10 | 10 and 7 states, 0.3 ms | 6.8 | 282 (216 quits) |
| `-w Utf8Sequences` (a prefilter) | 20 | 33 and 18 states, 1.6 ms | 0.8 | 15.3 |
| `-i Utf8Sequences` (a prefilter) | 20 | 35 and 19 states, 1.5 ms | 8.3 | 29.1 |
| `\wAh` | 323 | none: over 262,144 bytes, after 36 to 38 ms | | |
| `(\w+)Error` | 330 | none: over 262,144 bytes, after 39 ms | | |
| `[A-Z]\w+` | 324 | none: over 262,144 bytes, after 34 to 36 ms | | |
| `\w+\s+Error\s+\w+` | 664 | none: over 262,144 bytes, after 31 ms | | |
| `\b\w{12}\b` | 3,801 | none: over 1,000 states, at once | | |
| `\w{5}\s+\w{5}\s+\w{5}\s+\w{5}\s+\w{5}` | 7,946 | none: over 1,000 states, at once | | |
| `e[0-9]` | (`Pre`) | not asked: no `Core` | | |

**What it shows.**
1. **The port's dense search is 16 times slower a byte than its lazy one**: 27 ns (415 to 444 ms over the file) against 1.6 to 1.8.
   `Dfa/Search.lean`'s loop is generic over `[Automaton A]` with checked reads (PR-11 measured 28 ns in session 147), and the lazy DFA has
   `scanFwdFast` (P13.32). A scan written for `Dense.DFA` as `scanFwdFast` is written would make the same three reads a byte as the lazy
   one (the byte, its class, the transition), so it would reach the lazy DFA's speed and not pass it.
2. **One entry is cheaper, by 51 to 55 ns**: on `''` 218 to 221 ns an entry on the lazy DFA and 167 on the dense one, which is 41 to 44
   ms of `one_every_line`'s 432 (10%). On `.` there is no difference: the dense search reads about three bytes there at 27 ns each.
   **An estimate of the best case, with a fast scan** (those byte steps at the lazy loop's cost): a saving of about 105 ns an entry on
   `''` and 80 on `.`, so about 19% of `one_every_line` and 12% of `ctl_short_lines` (65,536 lines, 43.9 ms). Those are the two cases of the bench whose
   pattern is trivial and matches every line. No other case has a pattern that reaches `Core`, gets a dense DFA and enters it once a line.
3. **A build that fails costs 31 to 39 ms.** Four of the 15 patterns, each with one `\w`, determinize up to the 262,144 bytes and give up.
   Their cases take 19.6 to 44 ms in all (`one_only_matching_count`, `one_surrounding_words`, `one_only_matching`, `tree_unicode_word`):
   under grep-regex's limits each would be 80% to 200% slower at start-up, a regression by rule 3 wherever the case is eligible. rg makes
   the same attempt and its timings do not show it; the port's determinizer would have to be about a hundred times faster to follow.
4. **The dense search has no prefilter** (`Dfa/Search.lean`: the `pre` branches of `find_fwd` "wait for Phase 12"), and rg hands `Core`'s
   prefilter to the dense DFA: the three rows with one are 3.5 to 40 times slower.
5. **globset's regexes go through the same `Core.new`**, with `meta`'s defaults (30 states, 40 KiB): a small build took 0.1 to 4.6 ms
   here, and `walk_ignore_rules` (32.7 ms) compiles about 600 regex globs (PR-14). An estimate, not measured: 0.1 to 1.5 s more at
   start-up unless globset's configuration turns the dense DFA off. (In rg the crate does not ask for it either, `globset/Cargo.toml`;
   the feature reaches it through grep-regex's dependency.)

**What a step would need**, each a task or a decision of its own:
- a forward scan for `Dense.DFA` on the tables, proved equal to the `while` loop of `findFwdImp` (rule 1), and the same for the reverse
  DFA if `Core.search` is to use it;
- the `pre` branches of `find_fwd` and `prefilter_restart` ported, or the dense DFA built only where `Core` has no prefilter (a
  difference from rg);
- limits that are not grep-regex's (finding 3), and `dfa := false` for globset (finding 5): two more recorded differences;
- a dense branch in `Core.search`, `searchHalf`, `isMatch` and `trySearchMayfail`. `Core.search_eq_nofail` and its three siblings are
  stated relative to `Hyp`, `HypHalf`, `HypIsMatch` and `HypSlots`, which speak of `core.hybrid`; each would need a new field (the dense
  DFA answers as the PikeVM does, tested and not proved). That changes fixed statements (Phase 13 rule 1): the user's decision;
- the suites that assert a lazy DFA for a given pattern (`Tests/SearchWorkerLazy.lean`, `Tests/AutomataMetaHybrid.lean`; the capacities
  of `testdata/diff/later-dfa.sh` are derived there) checked pattern by pattern. Not done here.

**Recommendation: not planned.** The best case is two cases of the bench, and it costs a second engine in `meta` with five conditions. The
cost it removes, the entry into the lazy DFA, is what PR-22's candidates 1 and 4 remove on the lazy path itself, for every pattern
(A-42: candidate 1 accepted, candidate 4 after a prototype; neither planned). If a dense DFA still shows a gain after those, it is
measured again then. The session's survey called this item "wiring only"; that was wrong, and the user was told before the measurement.

### PR-29 The regex engine proved correct: the properties, in tiers (2026-11-27, session 272, status: accepted, A-45: PLAN.md Phase 20 and NP-7)

The user asked for the list of properties before a plan (A-45). The session read the engine (`Leangrep/RegexSyntax`,
`Leangrep/RegexAutomata`, `Leangrep/GrepRegex`, the searcher's calls), the proof library, and `reference/lean-regex` at `b268c97`.
- **lean-regex.** Its backtracker and PikeVM are proved sound and complete against a relational semantics (about 7,400 lines with
  Mathlib). Leftmost-first is a TODO in its `Spec.lean`. Its flat PikeVM (`regexvibe`) is tested against the plain one, not proved.
- **The yardstick.** A meaning for the HIR over bytes, validated by running it against the regex suite before any proof; the NFA's paths
  and its well-formedness.
- **Tier A: which lines rg prints.**
  - A1, the compiler: the NFA accepts what the HIR matches.
  - A2, the PikeVM: sound, complete, and its end belongs to a match at the leftmost start.
  - A3: no match crosses a line (`nonMatchingBytes`, the strip).
  - A4, literal extraction never skips a match: prefixes, exact prefixes, grep-regex's inner literals.
  - A5: `isImpossible` and the HIR's properties.
  - A6: the forward lazy DFA.
- **Tier B: what rg shows inside a line** (NP-7). The leftmost-first end, capture groups, the reverse NFA and the reverse lazy DFA,
  iteration.
- **Left out.** The parser and the translator (tested against Rust); the look-around assertions against a cleaner definition; the dense
  and sparse DFAs (off the search path).
- **The user chose** the HIR over bytes, all of tier A, tier B later, and small gated port changes (A-45).
- **What session 272 checked** (PROGRESS.md session 272; evidence in `/home/semar/.cache/leangrep-baselines/phase20-plan/`):
  - the 27 statements PLAN.md prints were typechecked;
  - every statement that can be run was run, with 0 mismatches;
  - three hand-built HIRs broke the first statements, which is why `Hir.WF` is a hypothesis;
  - the patches of P20.1, P20.6 and P20.15 were applied in scratch worktrees, and the four commands passed.
- **Scope limits in the statements.** `Hir.WF` and `TranslatesWF`; `TwoWayAgrees` and the haystack bound as in Phase 13; unanchored
  and non-earliest half searches; `utf8Empty = false`; leftmost-first; the matcher, not the searcher.

### PR-30 `Hir.eqb`: the derived `==` that `liftCommonPrefixGo` uses, written out (2026-11-27, session 272, status: accepted, A-46, for now: undone in the later tier, PLAN.md NP-7)

**What.** In `Leangrep/RegexSyntax/Hir.lean`:
- `DecidableEq` for five non-recursive types (`ClassUnicodeRange`, `ClassBytesRange`, `Look`, `LookSet`, `Properties`);
- `Hir.Class.eqb`, and `Hir.eqb`, `Hir.HirKind.eqb` and `Hir.eqbList` by mutual recursion;
- `liftCommonPrefixGo` calls `eqb first[common]! xs[common]!` where it called `==`.
The patch is PLAN.md P20.6.

**Why.** `instBEqHir.beq_1` is `opaque` (`#print` in session 272). Lean derives `BEq` for a nested inductive with a `partial`
function, so nothing can be proved about the prefix lifting, and through it about `Hir.alternation`. The strip, the fixed-strings HIR,
`-w` and `-x`, and the inner literals' regex are all built through `Hir.alternation`. `DecidableEq` cannot be derived for `Hir` itself
(session 272: "None of the deriving handlers ... applied"). This is the same problem as PR-16 (`Token`'s `==`).

**Same behaviour.**
- `eqb` compares as the derived `==` does: kinds recursively, classes by their ranges only (`IntervalSet`'s `BEq` ignores `folded`),
  properties by equality.
- Session 272 compared them on 1,492,194 pairs of sub-expressions of the regex suite's patterns and 4,000 random ones: no difference.
- With the change, the four commands pass: build 460 jobs, `lake test` exit 0, difftest 2903 passed, `lint: ok`.

**Cost.** About 40 lines and one call. It is timed by Phase 19's gate (PLAN.md P20.6). It deviates from Rust's text (`==`), not its
behaviour, for a Lean-specific reason, which the module's header records (CLAUDE.md rule 5).

### PR-31 The PikeVM's half search for `searchHalfNofail` (2026-11-27, session 272, status: accepted, A-46, for now: undone in the later tier, PLAN.md NP-7)

**What.**
- A new `PikeVM.searchHalf` in `Leangrep/RegexAutomata/Nfa/Thompson/PikeVM.lean`: `searchSlotsImp` with no slots, returning the
  `HalfMatch`.
- `Core.searchHalfNofail` in `Leangrep/RegexAutomata/Meta/Strategy.lean` calls it, with the cache plumbing of `isMatchNofail`.
- Rust's `search_half_nofail` runs `search_nofail` (the whole search, every slot of `capmatches`) and keeps the end.
The patch is PLAN.md P20.15.

**Why.** The PikeVM's threads, and so its match's end and pattern, do not depend on the slots it carries. Rust's form makes a proof of
the half search (A2) also prove the capture slots of each pattern's group 0, because `searchNofail` builds the match from them. Those
slots are tier B.

**Same behaviour.**
- The old and new forms were equal on 9,428 searches (the regex suite's leftmost-first tests, with and without `earliest`).
- With the change the four commands pass, including `automata-meta`'s `search_half_eq_nofail` and P13.30's theorems (the build
  checks them).
- `capmatches` is no longer written by a half search. Nothing depends on that: `searchSlots` takes its own slots, and
  `searchNofail` reads the slots of `capmatches` only after a match, which writes them.

**Cost.** About 10 lines. A deviation from Rust's structure for a proof (CLAUDE.md rule 5: recorded in the two modules' headers and
here). Probably a little faster (no slot copies), not measured.

### PR-32 `compile_spec`'s unanchored conjunct is false past the haystack's end (2026-11-28, session 287, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.14 prints, as the fifth conjunct of `Compiler.compile_spec`:
`∀ hay hs s0 e pid, hs ≤ s0 → (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔ ∃ hp : pid.asUsize < hirs.size, ∃ s, s0 ≤ s ∧ Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e)`.

**Counterexample** (`.lake/p20/P20.13/Evidence1.lean`, output `Evidence1.out`, run in session 287). Pattern `""` (`Hir.empty`), empty haystack,
`hs = s0 = 0`, `e = 5`, `pid = 0`.
- The right side holds with `s = 5`: `Matches.empty` holds at every `s`, and `matchEndsB` at 5 is `[5]`.
- The left side fails: the NFA from `startUnanchored` at 0 reaches the match state only at `e = 0` (`reach`: ends `[0]`); from `s0 = 1` it reaches only `e = 1`.

**Why.** `Matches` puts no bound on a position past `hay.size` (`Matches.span` gives `e ≤ max s hay.size`, not `s ≤ hay.size`). The unanchored
prefix `(?s-u:.)*?` advances only by reading a byte, so from `s0` it reaches `s0` itself, or an `s` with `s0 ≤ s ≤ hay.size`.

**The port is not at fault.** rg's prefix reads bytes too; the statement is the specification, and it is the specification that is wrong.

**The other conjuncts hold past the end.** The anchored, per-pattern and `StartsAnchored` conjuncts compare the same HIR at the same position on both
sides (no prefix; epsilon moves and look calls are the same on both sides), and the extended check (`compileStarts_spec/anchored`,
`/patterns` and `/starts`, `Builder.build_spec/*`, start positions up to one past the end, 0 wrong) agrees. Positions past the end are run only for
HIRs without look-around (the port's look-around reads the byte at the position and panics there).

**Options.**
- **A (recommended).** Replace `∃ s, s0 ≤ s ∧ Matches …` by `∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ Matches nfa.lookMatcher hay hs hirs[pid.asUsize] s e`.
  Exact; no new hypothesis; P20.13t's `compileStarts_spec` already proves this form.
- **B.** Keep the right side and add the hypothesis `e ≤ hay.size →` to the conjunct. Simpler to read; enough for A2 and A6, whose searches end at
  `input.end ≤ hay.size`.

**What each changes.** P20.14's printed statement (one conjunct), PLAN.md P20.14's text, and the `regex-spec` check `compile_spec/unanchored`, extended to start positions
past the end in the corrected form (floor kept). Nothing in the port. Until Q-47 is answered P20.14 waits; P20.13b to P20.13t do not
(P20.13t's statement implies either option).

### PR-33 `Utf8Compiler.add_spec` (P20.13j) is false for the first sequence (2026-11-28, session 296, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.13j prints `Compiler.Utf8Compiler.add_spec`, whose hypotheses are `Inv s.states u`, `OpenOn u p`, `StepR p t`,
`ht` (every range of `t` has `start ≤ end`) and `u.add t s = .ok (u', s')`; its first conjunct is `Inv s'.states u'`. For `p = #[]` the
conjunct is false.

**Counterexample** (`.lake/p20/P20.13j/Counter.lean`, run in session 296 with `lake env lean`). `u` comes from `Utf8Compiler.new` on
`Builder.new`; `u0 := { u with uncompiled := #[{ trans := #[{ start := 5, end := 5, next := u.target }], last := none }] }`; `p = #[]`,
`t = #[⟨0, 0⟩]`.
- `Inv s.states u0` holds: the one node's transition goes to `target` and is sorted, and `nodes_ok` says nothing more about a node whose `last` is `none`.
- `OpenOn u0 #[]` holds: `size = max 0 1 = 1`, and the third conjunct only says that node 0's `last` is `none`; it does not say that node 0
  has no closed transitions. `StepR #[] t` holds by its first disjunct (`0 < t.size`); `ht` holds.
- `u0.add t` succeeds: `prefixLen = 0` (node 0 has no `last`), `compileFrom 0` runs its loop zero times and `topLastFreeze` on a node without a `last`
  changes nothing, `addSuffix` sets node 0's `last` to `(0, 0)`. The `#eval` prints `ok; node 0: trans ends = #[5], last = (some (0, 0))`.
- The conclusion's `Inv` needs, in `nodes_ok`, `∀ t ∈ nd.trans.toList, t.end < l.start` for the new `last` `l = (0, 0)`: `5 < 0` fails.

**Why.** `OpenOn u #[]` is meant to say "the fresh compiler, with nothing open" (its doc comment), but its third conjunct only gives `last = none`,
not an empty node. For `p` non-empty the statement is true: after `compileFrom k` (`k` the shared prefix) node `k` is its old node with the last
transition closed to a new state, so its closed transitions are the old ones (each ends before `p[k].start`, by `Inv` and `OpenOn`, and `p[k].start ≤ p[k].end`
since `p[k]` is node `k`'s `last`) and `p[k] → id` (ends at `p[k].end < t[k].start`, by `StepR`): all end before the new `last` `t[k]`.

**The port is not at fault.** `u0` is not a state the compiler reaches: `Utf8Compiler.new` starts node 0 with no transitions, and a node that
has lost its `last` through `compileFrom` is never the root of an `OpenOn u #[]` state. The intermediate specification (`OpenOn`) is too weak.
`regex-spec`'s check `Utf8Compiler.add_spec` runs only states the compiler reaches, which is why it did not see this.

**Options.**
- **A (recommended).** Strengthen `OpenOn`'s third conjunct (P20.13h's printed definition) to
  `p.size = 0 → u.uncompiled[0]?.bind (·.last) = none ∧ ∀ nd, u.uncompiled[0]? = some nd → nd.trans = #[]`.
  `add_spec` stays as printed. Of the proved theorems only `new_spec` produces an `OpenOn` (`OpenOn u #[]`, line `Compiler.lean` P20.13h): its proof
  needs a small edit (the node is `{}`, whose `trans` is `#[]`); `compile_ok` does not mention `OpenOn` and `compileFrom_spec` takes `hopen` but does not use it
  (a signature that stays). `finish_compiled` (P20.13k) and `cUnicodeClass` (P20.13l) have not been proved: they use `OpenOn` as stated.
- **B.** Add the hypothesis `(hfirst : p.size = 0 → ∀ nd, u.uncompiled[0]? = some nd → nd.trans = #[])` to `add_spec` (P20.13j's printed statement).
  P20.13h is unchanged; P20.13l's loop invariant must then carry and discharge it (true of the fresh compiler, and `p.size = 0` only at its first step).

**What each changes.** *A*: PLAN.md P20.13h's printed `OpenOn` block (one conjunct), the `new_spec` proof in `Compiler.lean` (a Lean edit of an earlier task's
module, so the repo's procedure for a printed definition: the coordinator's go-ahead), `Tests/RegexSpec.lean`'s decidable form `u8OpenB` (its third
disjunct gains the empty-`trans` condition; all checks hold on the states they run, since `new` starts node 0 empty), and the `regex-spec` check
counts stay. *B*: PLAN.md P20.13j's printed statement (one hypothesis) and P20.13l's text (the invariant); no Lean file of an earlier task changes;
the decidable form of the check `Utf8Compiler.add_spec` gains the premise (it holds on every reached state). Nothing in the port. Until Q-48 is
answered P20.13j waits (P20.13k and P20.13l depend on it); P20.13m and the tasks that do not use the UTF-8 compiler do not.

### PR-34 `LiteralTrie.add_spec` (P20.13m) is false: `LiteralTrie.WF` does not say the trie is a tree (2026-11-28, session 297, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.13m prints `LiteralTrie.WF` (five fields: `nonempty`, `next_lt`, `chunks_tile`, `chunk_sorted`, `leaf_match`) and
`LiteralTrie.add_spec`: from `t.WF`, `t.rev = false` and `t.add bytes = .ok t'` it concludes `t'.WF ∧ t'.rev = false ∧ ∀ w, Accepts t' 0 w ↔ Accepts t 0 w ∨ w = bytes.data.toList`.
The iff fails for a `t` in which one state has two incoming transitions.

**Counterexample** (`.lake/p20/P20.13m/Scratch.lean`; output `.lake/p20/P20.13m/counterexample.out`, run in session 297 with `lake env lean`).
`t := { states := #[{ transitions := #[⟨a, 1⟩, ⟨b, 1⟩] }, { chunks := #[(0, 0)] }], rev := false }` (`a = 97`, `b = 98`).
- `t.WF`, field by field. `nonempty`: 2 states. `next_lt`: state 0's transitions go to 1, and `0 < 1 < 2`; state 1 has none. `chunks_tile`: state 0 has no
  frozen chunk and `activeChunkStart = 0 ≤ 2`; state 1's chunk `(0, 0)` at `j = 0` has `0 ≤ 0 ≤ 0` and starts at 0, `activeChunkStart = 0 ≤ 0`.
  `chunk_sorted`: state 0's one chunk `(0, 2)` has `a < b`; state 1's chunks `(0, 0)` and `(0, 0)` are empty. `leaf_match`: state 1 is a leaf with `chunks ≠ #[]`.
- `Accepts t 0 = {[a], [b]}` (state 1 is a match state).
- `t.add "ab"` is `.ok t'` with `t'.states = #[{[(a,1),(b,1)], []}, {[(b,2)], [(0,0)]}, {[], [(0,0)]}]`: `getOrAddState 0 a` finds state 1; `getOrAddState 1 b` pushes state 2 and
  inserts `(b, 2)` into state 1; `addMatch` marks state 2. (The `#eval` prints `some [([(97, 1), (98, 1)], []), ([(98, 2)], [(0, 0)]), ([], [(0, 0)])]`.)
- `Accepts t' 0 [b, b]` holds: `0 -b-> 1 -b-> 2`, and state 2 has a chunk. But `[b, b]` is not in `Accepts t 0` and is not `[a, b]`: the right side of the iff is false.

**Why.** `WF` says nothing about incoming transitions. A new string goes through the states of its path, and a state shared with another path (`a` and `b` both lead to state 1)
gives the new string's suffix to every path that reaches it. In a tree, each non-root state has one parent, so the path to the new state is unique and the iff holds.

**The port is not at fault.** `LiteralTrie.forward` is `#[{}]` and `add` only appends a state as a leaf of the state it was reached from, so every trie the port builds is a tree
(and the `regex-spec` check `LiteralTrie.add_spec` runs only tries built by `add`, which is why it did not see this). `WF` is too weak.

**Options.**
- **A (recommended).** Add a sixth field to `LiteralTrie.WF` (P20.13m's printed structure), after `leaf_match`:
  ```lean
    parent_unique : ∀ (v1 v2 i j : Nat) (st1 st2 : LiteralTrie.State),
      t.states[v1]? = some st1 → t.states[v2]? = some st2 →
      ∀ (tr1 tr2 : LiteralTrie.Transition), st1.transitions[i]? = some tr1 → st2.transitions[j]? = some tr2 →
      tr1.next.asUsize = tr2.next.asUsize → v1 = v2 ∧ i = j
  ```
  `add_spec` and `forward_wf` stay as printed. `forward_wf` needs one more conjunct of its `WF` (the empty trie has no transition: trivial). `add_spec`'s proof needs the field
  in the induction over the bytes (`getOrAddState` keeps it: a found child changes nothing; a new child is a state no transition reaches, and its one new incoming transition is the inserted one).
  P20.13n's `compile_hir` takes `t.WF`: it only gains a hypothesis, which it already gets from `forward_wf` and `add_spec`.
- **B.** Another form the user prefers, for instance stating `add_spec` only for the tries reachable from `forward` by `add` (an inductive predicate `Reachable`, with `WF` unchanged).

**What each changes.** *A*: PLAN.md P20.13m's printed `WF` block (one field; the coordinator replaces the block and the task text), and the `regex-spec` check
`LiteralTrie.add_spec`, which can also check `parent_unique` in decidable form (counts and floors stay). *B*: P20.13m's printed `add_spec` and the way P20.13n gets its trie.
P20.13n's printed `compile_hir` is unchanged under A. Nothing in the port. Until Q-49 is answered P20.13m waits (P20.13n depends on it); the tasks that do not use the literal trie do not.

### PR-35 `Builder.build_shape` (P20.13p) is false for a builder of more than `StateID.LIMIT` states (2026-11-28, session 298, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.13p prints `Builder.build_shape`: from `b.build a u = .ok nfa`, `Builder.Closed b.states` and `Builder.GotoEnds b.states` it gives a renumbering
`rm` with, among others, `∀ k < nfa.states.size, ∃ sid st st', b.states[sid]? = some st ∧ st.goto = none ∧ (rm[sid]!).asUsize = k ∧ …` and the one-to-one conjunct
(`rm[x]! = rm[y]! → x = y` for kept states). Both fail for a builder with more than `StateID.LIMIT` states.

**Counterexample** (argued, not run: the builder is too large to build, 2^31 states; the two facts it rests on were run in `.lake/p20/P20.13p/Scratch.lean`).
`b := { states := Array.replicate 2147483648 Builder.State.fail }` (`2147483648 = 2^31 = StateID.LIMIT + 1`), `a := u := StateID.ZERO`.
- `b.build a u` is `.ok nfa`: it has no size check. `patternId` is `none`; `setCaptures #[]` succeeds; the first loop pushes one `fail` state per builder state; `empties` stays empty,
  so the second loop does nothing; `remap`, `intoNfa` cannot fail.
- `Builder.Closed b.states` holds (no state has a successor) and `Builder.GotoEnds b.states` holds (no state has a `goto`, so every state is its own chain's end, `GotoPath.refl`).
- `NFA.add` numbers the pushed state with `StateID.must self.states.size`. `StateID.must` is `new` with a panic on `.error`, and `new` accepts only values `≤ StateID.MAX = 2147483646`
  (`#eval StateID.LIMIT` prints `2147483647`; `(StateID.must (StateID.LIMIT - 1)).asUsize` prints `2147483646`; `StateID.must StateID.LIMIT` prints `PANIC … invalid StateID value`
  and returns `StateID.ZERO`). So the kept state `sid = 2147483647` (the state that has `k = 2147483647` NFA states before it) gets `rm[sid]! = StateID.ZERO`, and the conjunct
  `(rm[sid]!).asUsize = k` fails (`0 ≠ 2147483647`); `rm[sid]! = rm[0]!` with `sid ≠ 0` fails the one-to-one conjunct. Every builder of at most `StateID.LIMIT` states has `k ≤ size - 1 ≤ StateID.MAX`.

**The port is not at fault for the builders the compiler makes.** `Builder.add` (the only way the compiler pushes a state) runs `StateID.new self.states.size` first and throws `tooManyStates`
when it is above `StateID.MAX`, so a builder that is built with `.ok` has at most `StateID.MAX + 1 = StateID.LIMIT` states, as in Rust (`builder.rs`: `StateID::new(self.states.len())` at `add`).
`Builder.build` itself has no check, because in Rust it has none either (Rust's `NFA::add` calls `StateID::new(…).unwrap()` after the same check).

**Options.**
- **A (recommended).** Add the hypothesis `(hsz : b.states.size ≤ StateID.LIMIT)` after `hge` in `Builder.build_shape` (P20.13p), the same in `Builder.build_spec` (P20.13q), and P20.13t
  (`compileStarts_spec`) discharges it for the compiler's builders: each `Builder.add` checks `StateID.new self.states.size`, so a successful compile has at most `StateID.LIMIT` states
  (a lemma next to `addSpec_ok`: `add` succeeding gives `(add s).states.size ≤ StateID.LIMIT`; the other builder calls keep the size or go through `add`).
- **B.** Another form the user prefers.

**What each changes.** *A*: PLAN.md P20.13p's printed statement (one hypothesis), P20.13q's printed `build_spec` (one hypothesis; its proof passes it on), and P20.13t's text (one
more conjunct to prove of the compiler's builders). The `regex-spec` checks are unchanged: the corpus never comes near the limit. Nothing in the port. Until Q-50 is answered P20.13p
waits (P20.13q to P20.13t depend on it); P20.13j and P20.13m wait for Q-48 and Q-49 as well.

### PR-36 `PikeVM.search_spec` (P20.16) is not provable as printed: no bound on the state count, and no hypothesis on the prefilter (2026-11-28, session 299, status: accepted, A-47, option A)

**What is not provable.** PLAN.md P20.16 prints `PikeVM.search_spec` (`PRIMARY_SPEC` A2): `∃ Inv, Inv vm.createCache ∧ (Inv kept by `searchSlots`) ∧ (Inv kept by `searchHalf`) ∧ …`,
under `hwf : nfa.WF`, `hsa`, `hutf8` and `hkind`, for every `cfg : PikeVM.Config`. Two things the hypotheses allow break its first three conjuncts. Neither is a bug of the port for what
the port builds (found in session 299, while planning P20.15's tasks; session 272 did not see them: the `regex-spec` checks only run reachable values).

**Finding 1: no bound on the state count** (argued, not run: the NFA is too big to build; the two facts it rests on were run, `.lake/p20/P20.15/Evidence1.lean`, `Evidence1.out`).
- `NFA.WF` (P20.13) says every successor and start is below `nfa.states.size`, and nothing about `nfa.states.size` itself.
- `PikeVM.createCache` is `Cache.new`, which resizes each sparse set to `nfa.states.size`. `SparseSet.resize` panics above `StateID.LIMIT` and returns the default set. `#eval StateID.LIMIT` prints
  `2147483647`; `(SparseSet.new (StateID.LIMIT + 1)).capacity` prints a `PANIC … sparse set capacity cannot exceed 2147483647` and `0`; `((default : SparseSet).add 0).len` prints a `PANIC … 0 exceeds
  capacity of 0` and `0`.
- So for a well-formed NFA of more than `StateID.LIMIT` states (e.g. `Array.replicate 2147483648 .fail` with `startAnchored = 0`, no match state reachable, or one with a match state at index 0) the
  sets have capacity 0; the first `add` of a search panics and gives the default set again, and no invariant "the capacity is the state count" holds of `vm.createCache`.
- The port is not at fault for NFAs under the limit, and `Builder.add` stops a compile above it (`tooManyStates`, as PR-35 says), so no NFA the compiler builds has more states.

**Finding 2: no hypothesis on the prefilter, in conjuncts 2 and 3** (`.lake/p20/P20.15/Evidence2.lean`, `Evidence2.out`, control `Evidence2ctl.lean`, `Evidence2ctl.out`; also `Evidence1.out`).
- Conjuncts 2 and 3 (`Inv` kept by `searchSlots` and `searchHalf`) have no `PrefilterSkips`, no `Input.Valid`, and `cfg` is any configuration. A `Prefilter` is an arbitrary structure value.
- `searchLoop`, when `curr` is empty and there is a prefilter, sets `pos` to the start of `pre.find haystack ⟨pos, input.end⟩`, then continues with `pos + 1`. Its measure `input.end + 1 - pos` needs that start to be at least `pos`.
  Nothing makes `find` do that for an arbitrary value.
- **Counterexample.** `pre := { pre := .memmem (Memchr.memmem.Finder.new ByteArray.empty), isFast := true, maxNeedleLen := 0 }` (the empty-needle finder clamps the span to the haystack), the regex `a`
  built with `(PikeVM.Builder.new.configure { pre := some (some pre) }).build "a"`, and `input := { Input.new "".toUTF8 with span := ⟨5, 7⟩ }` (a span past the haystack's end, not `Input.Valid`).
  - `pre.find "".toUTF8 ⟨5, 7⟩` is `some ⟨0, 0⟩` and on `"ab"` it is `some ⟨2, 2⟩`: before the span's start (`#eval`, `Evidence1.out`).
  - `searchHalf` of that VM on that input never returns: `timeout 30 lake env lean Evidence2.lean` exits 124 (nothing printed: the `#eval` of the search does not end). The positions go `5 → 0, 1 → 0, 1 …`.
  - Controls (`Evidence2ctl.out`, exit 0 in 0.5 s): the same VM on span `⟨0, 0⟩` prints `none`; a VM without a prefilter on the same input prints `none`.
- A `partial_fixpoint` definition that does not terminate has an arbitrary value (the bottom of the flat order), so `Inv` cannot be shown to survive: the cache of that run is not constrained. Making the
  input `Input.Valid` does not repair it: a hand-built Aho-Corasick or Two-Way value can also give an earlier start. The prefilters `Choice.new` builds return a start at or after the span's (this is part
  of P13.13's contracts, `Choice.find_sound_skip`: to be checked by the task that discharges the hypothesis).

**Options.**
- **A (recommended).** Add to P20.16's statement `(hsz : nfa.states.size ≤ StateID.LIMIT)` and, for conjuncts 2 and 3 (the preservation of `Inv`), the hypothesis
  `(hmono : ∀ pre, cfg.getPrefilter = some pre → ∀ hay span sp, pre.find hay span = some sp → span.start ≤ sp.start)`; conjuncts 4 and 5 already carry `PrefilterSkips`, whose first clause says it
  for their input. P20.19 discharges `hmono` for the prefilters `Choice.new` builds (the strategy's `pre`), and `hsz` comes from the compiler (`Builder.add` checks `StateID.new`; P20.13t's lemma of PR-35).
- **B.** Put the bound into `NFA.WF` (P20.13's printed definition, used since P20.13a) instead of `hsz`, and add `hmono` to the statement as in A. Every proof of the phase that builds an `NFA.WF` then
  proves one more field (`compile_spec`, `Builder.build_spec`).

**What each changes.** *A*: P20.16's printed statement (two hypotheses; the proofs of P20.15's tasks carry them), P20.19's text (discharging `hmono`, passing `hsz`). *B*: also `NFA.WF` in
`LeangrepProofs/RegexAutomata/Nfa/Thompson/Nfa.lean` and the statements that build it. P20.15's intermediate statements (P20.15a to …) carry `hsz` and `hmono` explicitly where they are needed; they
serve option A directly, and under B `hsz` comes from `NFA.WF`. The `regex-spec` checks are unchanged (the corpus never comes near the limit, and the port's prefilters never go back). Nothing in the port.
Until Q-51 is answered P20.16 waits; P20.15's tasks may go on.

### PR-37 `DFA.trySearchFwd_spec` (P20.18) is false as printed: a cache primed by an anchored search (2026-11-28, session 309, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.18 prints `DFA.trySearchFwd_spec` (`PRIMARY_SPEC` A6): `∃ Inv : Cache → Prop, Inv (Cache.new dfa) ∧ ∀ input c, Inv c → Inv ((dfa.trySearchFwd input).run c).2 ∧ (input.Valid → input.anchored = .no → … HalfSpec …)`.
The first conjunct (the preservation of `Inv`) has no hypothesis on the input, so it covers anchored searches. Found in session 309, while planning P20.17's tasks (`regex-spec` only runs unanchored searches; the checked evidence is `.lake/p20/P20.17/Adv18.lean`, run with `lake env lean`, no port change).

**Counterexample** (every hypothesis of the statement holds; the coordinator re-ran it).
- Pattern `(?:b*c)+`, haystack `cbbXXc`. Matches start only at 0 (end 1) and at 5 (end 6): the leftmost match is `[0,1)`.
- `cfg = { pre := some (some P), specializeStartStates := some true }` with `P := { pre := .byteSet (256 bytes, nonzero only for 'c'), isFast := true, maxNeedleLen := 1 }` (a pure Lean prefilter; `Choice.new` builds such sets). `P` meets `PrefilterSkips`:
  `find` from `pos` gives the first `c` at or after `pos` (0, then 5), none from 6, and `Starts = {0, 5}`, so no start lies in `[pos, sp.start)` and none after a `none`.
- `dfa := (Hybrid.Builder.new.configure cfg).buildMany #["(?:b*c)+"]`. `c1` is the cache one anchored search (`anchored := .yes`, the whole haystack) leaves from `dfa.createCache`.
- **Results.** The unanchored search (`input.anchored = .no`, valid, `earliest = false`) on `dfa.createCache` returns `some` with offset 1 (correct). On `c1` it returns offset 6. `HalfSpec` wants the end of a match that starts at 0; none ends at 6.
- Why `Inv` cannot save it: `Inv` is chosen by the prover. It holds for `Cache.new dfa`, and the first conjunct makes it hold for `c1` (the anchored search is an input). The second conjunct then fails on `c1`.

**Mechanism** (the traced states, `trace` in `Adv18.lean`). The anchored search caches its start state (state id 24) tagged `start` (`specializeStartStates`). In the unanchored search the states are 48 (start), 56, 40 (a match state), then,
after `cbb` (k = 3), the state with the bytes of the anchored start state: the threads left are the closure of the anchored start (the prefix thread was dropped at the match, so the list has no unanchored-start state). `addBuilderState` finds those bytes in `statesToId`
and returns the tagged id 24. `fwdAfter` sees `isStart` with `mat = some 1` recorded, runs the prefilter from k = 3 (`find` gives 5), and jumps there (`span.start > at`), dropping the live threads; the search ends with the match at 6.
In a cache that only unanchored searches used, the unanchored start states hold the prefix thread, which a match drops, so a state after a match never has the bytes of an unanchored start state; the jump after a match cannot happen.

**Meta level.** `Meta.Regex.builder.configure { utf8Empty := false }` on the same pattern (strategy `core`): `searchHalfWith` on the cache an anchored `searchHalfWith` left returns offset 1, as on a fresh cache. Not reproduced there (the meta regex's forward lazy DFA either has no prefilter or never jumps for this pattern).
rg's own flow never builds an anchored input (`Leangrep/GrepRegex`, `Searcher`, `Matcher`), and after a lazy DFA match the capture search is anchored on the PikeVM (`Core.searchSlots`), so the port's use by rg is not known to be affected. Rust's `find_fwd_imp` has the same shape (the jump on a start-tagged state, `return Ok(mat)` on none),
and Rust's cache is shared by anchored and unanchored searches too: as far as reading it shows, its behaviour is the same.

**Options.**
- **A (recommended). Statement only.** Preservation of `Inv` is claimed for unanchored searches: `∀ input c, Inv c → input.anchored = .no → Inv ((dfa.trySearchFwd input).run c).2 ∧ (input.Valid → (the rest as printed, without its own `input.anchored = .no →`))`.
  The proof then has no anchored search to survive (`Inv` need not hold after one).
  - **P20.19's printed text changes too.** `Regex.CacheOf` has four constructors that allow any input: `searchHalf`, `isMatch`, `search` and `searchSlots`. Each reaches the forward lazy DFA with the input as given
    (`Core.searchHalf`, `Core.isMatch` and `Hybrid.Regex.trySearch` call `trySearchFwd input`, `Core.searchSlots` calls `Core.search`). So each of the four needs the hypothesis `(hno : input.anchored = .no)`, the lines
    `| searchHalf (input : Input) (c : Cache) (h : Regex.CacheOf re c)`, `| isMatch …`, `| search …` and `| searchSlots …` of the printed block. The two theorems already assume `input.anchored = .no` for their own input.
    The caches rg's matcher makes are within this `CacheOf` (it never builds an anchored input). A cache an anchored search touched is outside the theorems; it is not known to be wrong for the meta regex, only not proved.
  - Changes: PLAN.md P20.18's statement (one hypothesis moved) and P20.19's `CacheOf` (four constructors). Checks: `regex-spec` already runs unanchored searches only. The port is unchanged.
- **B. Port change.** In `Search.fwdAfter` take the prefilter's jump only when `mat.isNone` (a start-tagged state after a match goes on with `at + 1`, as the no-prefilter branch does). Sound: a start state reached with `mat = none` is the unanchored start state, since the
  prefix thread is only dropped by a match, and after a match no jump is wanted. The statement stays as printed (an anchored search has `pre = none`, so it keeps `Inv` as well).
  - It is a deliberate difference from Rust (`find_fwd_imp` has the same shape and no such guard) and a third timed port change (Phase 20 rule 4 lists two): a patch, the gate script (`.lake/p19/gate.sh`), the four commands, the paired timing, and the proofs of the loop (task (g)) carry the guard.
  - Changes: `Leangrep/RegexAutomata/Hybrid/Search.lean`, PLAN.md Phase 20 rule 4, P20.17's loop task, P20.18 (waits for the patch). P20.19 unchanged.
- **C. A hypothesis on `cfg`.** Add `cfg.getSpecializeStartStates = false ∨ cfg.getPrefilter = none`: no start state is tagged, so `fwdAfter` never takes the jump. The statement becomes true, but it excludes the configuration the meta regex builds
  (setting a prefilter turns `specializeStartStates` on), so P20.19 could not use it for a `Core` with a prefilter. Not recommended.

Until Q-52 is answered P20.18 waits. P20.17's tasks that do not depend on it (the encoding, `epsilonClosure` and `next`, the look-around flags, the byte classes, the start states) go on; the cache and loop tasks are written only where their statements do not depend on the answer.

### PR-38 `Rep` does not fix the place of the prefix loop state: P20.17c's `next_rep` is false as printed (2026-11-28, session 315, status: accepted, A-47, option A)

**What is false.** PLAN.md P20.17c prints `next_rep`: from `Rep nfa input anch k S mat th rs` (and the hypotheses `hwf`, `hsz`, `hpre`, `hsum`, `hrev`, `hkind`, `hv`, `hno`, `hsa`, `hanch`, `hk`, `hq`, `hs1`, `hs2`, `hstack`) it concludes `Rep` at `k + 1` for `next`'s state, with the match `next` records. `Rep.ids` is `(recomp nfa S u).filter (fun q => !nfa.isPrefixState q && !nfa.isCaptureState q) = th.map (·.1)`: it removes the unanchored prefix's two states before comparing, so it does not say where the prefix loop state (`nfa.prefixState`, the byte range `0..255` back to the unanchored start) stands in the list. `next` steps the states of `recomp nfa S u` in order, and stepping the prefix loop state starts the closure of the unanchored start, whose threads have start `k + 1`. A state with the prefix loop state before a thread therefore gives a thread list with the start `k + 1` before older starts: no `th'` with non-decreasing starts exists. Found in session 315, while writing the tasks for `next_rep` (P20.17c2); the check is `.lake/p20/P20.17c2/Weird.lean`, run with `lake env lean` (no port change; the coordinator re-ran it and checked by hand that the starts are forced).

**Counterexample** (every hypothesis of `next_rep` holds).
- The hand-built NFA `prefix-by-hand` of `Tests/RegexSpec.lean` (`handNfas`: the compiler's prefix written by hand; `nfaWfB`, `prefixShapeB`, `lookSummaryB` are true; `startAnchored` is 2 and `startUnanchored` 0, so `hsa` is vacuous): state 0 `binaryUnion 2 1` (the unanchored start), state 1 `byteRange 0..255 -> 0` (the prefix loop state), state 2 `byteRange 'a' -> 3`, state 3 `match`.
- Haystack `ba`, `k = 1`, `kind = leftmostFirst`, `mat = none`, `rs = none`, `anch = false`.
- `S` with the ids in the order the DFA builds, `[0, 2, 1]`: `Rep` holds at `k = 1` (`repB` returns `""`) and at `k + 1` for `next`'s state `[3, 0, 2, 1]` (its ids; `""`).
- `S` with the same members and the prefix loop state first, `[1, 0, 2]` (`stOkB` true, so `S.Ok`): `Rep` holds at `k = 1` (`repB` returns `""`, `th = [(2, 1)]`). `next` on `a` gives the ids `[0, 2, 1, 3]`; at `k + 1 = 2` the thread list is state 2 (the only path is from start 2), state 3 (start 1: 2 -a-> 3), in that order, so `repB` returns `"threads:order"`. State 2 at position 2 has no path from start 1, and state 3 at position 2 none from start 2, so the starts are forced and no sorted `th'` exists: the conclusion `∃ th' rs', Rep ...` is false.
- A second kind: a match state after the prefix loop state in the list. `next` steps the prefix loop state first, then breaks at the match; the state matches, and the new start-`k + 1` thread is live, so `record` (`∀ t ∈ th', t.2 ≤ r`) fails (`Enum.out`: `re a|b hay="ba" k=1 ids=[0,1,3,2]`, `record`).

**How wide** (`Enum.lean`, `Enum.out`). Every ordered list of up to 4 distinct non-capture states (all `State.Ok`) of the 8 hand-built NFAs and 8 compiled NFAs (`a`, `ab`, `a|b`, `a*b`, `(?:a|b)c`, `^a`, `\ba`, `a$`), short haystacks, every `k`, `mat = none`: 1,246 states have `Rep` at `k`, 301 fail at `k + 1` (`threads:order`, `record`). Every failure has the prefix loop state in `recomp nfa S u` and not last; with it last there are 0 failures. On the real lazy DFAs the prefix loop state is last in `recomp` at every position (`RealF1.lean`, 15 patterns on 8 haystacks, 700 positions, 0 failures: the closure of the unanchored start pops the second alternative, `prefixState`, last, and `next` appends that closure after the stepped threads). So this is a gap in `Rep`, not a port bug.

**Options.**
- **A (recommended). A field of `Rep`.** Add at the end of `Rep`:
  `prefix_last : nfa.startAnchored ≠ nfa.startUnanchored → nfa.prefixState ∈ recomp nfa S (unitAt input.haystack k) → (recomp nfa S (unitAt input.haystack k)).getLast? = some nfa.prefixState`.
  `next_rep` keeps its printed statement and proves the field at `k + 1` (a step that reaches the prefix loop state appends the closure of the unanchored start, which ends with it; a step that breaks at a match adds none, and the field is then vacuous).
  - What it does to the other printed statements whose conclusion is a `Rep` (scratch check `AdvA.lean`, `AdvA.out`, run with `lake env lean`, `repB` unchanged and `prefixLastB` added: no file of the repository edited): **P20.17e `startBuilder_rep`** holds as printed: the start state of `startUnanchored` in each of the 6 `Start` configurations, with 6 units (`a`, `\n`, a space, `x`, `\r`, the end of input), on the 13 `classCases` DFAs, 12 more patterns and the 8 hand NFAs: 1,188 (state, unit) pairs, the prefix loop state last in `recomp` every time. Its proof gets one more clause (the closure of `startUnanchored` ends with `prefixState`: `PrefixShape` and the stack pops the second alternative last); its "How" would say so. **P20.17f `rep_equiv`** holds as printed, and its proof for the new field is a list equality: `State.Equiv` gives `recomp nfa S u = recomp nfa T u` (checked on 261,408 (T, S', unit) triples: the successors of 487 states on bytes of one `ByteEquiv` class, `equivB` true: 0 differ), so `prefix_last` moves from `S` to `T` unchanged. The other P20.17f statements and P20.17g do not mention `Rep`.
  - Changes: `Rep` in `LeangrepProofs/RegexAutomata/Util/Determinize.lean` (one field; nothing constructs or uses `Rep` yet); `repB` in `Tests/RegexSpec.lean` (a `"prefix_last"` case, the floors of the checks that call it stay, they gain checks); PLAN.md P20.17c's text of `Rep` (the definition bullet) and its "How" for `next_rep` (item 5); P20.17e and P20.17f: "How" only (a clause each), no statement. Nothing in the port.
- **B. `ids` keeps the prefix states' places.** `Rep.ids` would compare the unfiltered list (the prefix states with starts of their own), so the place of every state is fixed. Rejected: `th` is the PikeVM's thread list, and the prefix states are no PikeVM threads (`NFA.Threads` asks a path from the anchored start; the loop state has none), so `Threads`, `Covers`, `EpsClosedNC` and `round_covers` of P20.15 no longer apply as they are; every statement and check that reads `th` changes (P20.17c to P20.17f, P20.18).
  - Changes: `Rep` and its definitions (`ids`, `threads`, `closed`, `covers`), `repB`, P20.17c, P20.17e, P20.17f and P20.18 statements and "How". Nothing in the port.
- **C. A hypothesis on `next_rep` only** (the order of `recomp nfa S u`, for example the field's text as a hypothesis `hlast`). Rejected: the conclusion's `Rep` at `k + 1` is the next call's hypothesis, so the loop would have to prove `hlast` for the new state by itself, and the proof of it is the same one as in A; it only moves the field out of `Rep` into every use. A variant, a separate predicate `PrefixLast` next to `Rep` (hypothesis and conclusion of `next_rep`, a conjunct of `startBuilder_rep` and `rep_equiv`), is equivalent to A and changes four printed statements instead of none.
  - Changes: P20.17c's `next_rep` statement (a hypothesis, and for the variant a conclusion), for the variant P20.17e and P20.17f statements too, `repB` or a new checker, P20.18's use. Nothing in the port.

Until Q-53 is answered, P20.17c (`next_rep`, and the tasks of P20.17c2 whose statements mention `Rep`), P20.17e and P20.17f wait; P20.17c2 writes the tasks whose statements do not depend on `Rep` (the congruence of `epsilonClosure`, the head of `next`, the step loop of `nextTail`).

### PR-39 PR-36's `hmono` (A-47) holds only for haystacks below `USize.size`: P20.19 cannot discharge it as worded (2026-11-28, session 323, status: accepted, A-48, option X)

**What A-47 took.** PR-36 option A: `PikeVM.search_spec` (P20.16) takes `(hsz : nfa.states.size ≤ StateID.LIMIT)` and, for its conjuncts 2 and 3,
`(hmono : ∀ pre, cfg.getPrefilter = some pre → ∀ hay span sp, pre.find hay span = some sp → span.start ≤ sp.start)`, for **every** `hay`; P20.19 was to
discharge `hmono` for the prefilters `Choice.new` builds, "from P13.13's `Choice.find_sound_skip`" (the coordinator's brief for session 323; PR-36 only said the contracts of P13.13).

**The finding** (found while applying A-47, session 323; `.lake/p20/A47a/FindMono.lean`, `FindMono.out`).
- `Choice.find_sound_skip` (P13.27) does not give it: it says that if a needle occurs at `p`, `find` returns a start `≤ p`. `Choice.find_exact` (P13.26) does: its `→` direction
  gives `OccursIn needles[id]! hay span sp.start`, and `OccursIn` starts with `span.start ≤ p`. But `find_exact` takes `hsz : hay.size < USize.size` (and `hTW`, the Two-Way hypothesis).
  `FindMono.lean` proves, with those two hypotheses, `Choice.find_start_ge` (the conclusion `span.start ≤ sp.start` from `c.find hay span = some sp`) in three lines; axioms: propext, Classical.choice, Quot.sound.
- The bound cannot be dropped for `.memchr`, `.memchr2` and `.memchr3` (argued from the code, not run: no such array can be built). `Memchr.findByte` clamps `[start, stop)` to the haystack, then scans from
  `start.toUSize`. `Nat.toUSize` wraps (`#eval (2 ^ 64 + 1 : Nat).toUSize` prints `1`, `FindMono.out`). For a haystack of more than 2^64 bytes (it exists in the logic; "true of every array at run time, not
  provable in Lean" is P13.13's `hsz`) and `span.start = 2^64 + 1`, the scan starts at 1 and can return an index below `span.start`. So `hmono` for all `hay` is false of those prefilters.
- The corpus agrees with the bounded statement: the new `regex-spec` check `Prefilter.find_mono` runs every prefilter `Core` builds from the corpus's prefix literals (`Prefilter.new` on `Prefilter.needles`) on spans
  `[a, b)` with `a` from 0 to two past the haystack's end and `b` in `{0, a, a + 1, hay.size, hay.size + 2}` (before, at and after the matches; empty, inverted and past-the-end spans): 37,095 cases, 0 wrong (floor 35,240).

**Why it matters.** Conjuncts 2 and 3 of `search_spec` (`Inv` kept by `searchSlots` and `searchHalf`) are for every `input`, and `searchLoop`'s measure needs `hmono` on that input's haystack; P20.19's `Regex.CacheOf`
quantifies over every input of `searchHalfWith`, `isMatchWith`, `searchWith` and `searchSlotsWith`. P20.19's own inputs have the bound (`Input.Valid.size_lt`, conjuncts 4 and 5 and both closing theorems), and so
does every real haystack, so every cache rg's searches make is still within `CacheOf` under X.

**Options.**
- **X (recommended): the bound where it is true.** New lines of P20.16's statement (typechecked with `sorry`, `.lake/p20/A47a/Stmts16X.lean`; `hsz` as PR-36 prints it):
  ```lean
        (hsz : nfa.states.size ≤ StateID.LIMIT)
        (hmono : ∀ pre, cfg.getPrefilter = some pre → ∀ hay span sp, hay.size < USize.size →
          pre.find hay span = some sp → span.start ≤ sp.start) :
        ∃ Inv : PikeVM.Cache → Prop, Inv vm.createCache ∧
          (∀ input slots c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchSlots input slots).run c).2) ∧
          (∀ input c, Inv c → input.haystack.size < USize.size → Inv ((vm.searchHalf input).run c).2) ∧
  ```
  (conjuncts 4 and 5 and the `PRIMARY_SPEC (A2)` line stay). P20.19's four `CacheOf` constructors take the bound (typechecked, `.lake/p20/A47a/CacheOfX.lean`; the A6 session adds `hno : input.anchored = .no`
  to the same four, so the two changes are made in one pass over them):
  ```lean
    | searchHalf (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c) :
        Regex.CacheOf re ((re.searchHalfWith input).run c).2
    | isMatch (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c) :
        Regex.CacheOf re ((re.isMatchWith input).run c).2
    | search (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c) :
        Regex.CacheOf re ((re.searchWith input).run c).2
    | searchSlots (input : Input) (hsz : input.haystack.size < USize.size) (slots : Array (Option Nat)) (c : Cache) (h : Regex.CacheOf re c) :
        Regex.CacheOf re ((re.searchSlotsWith input slots).run c).2
  ```
  P20.19 prints, with `sorry`, the lemma it needs (`P20.19` already has `htw : TwoWayAgrees`, which gives `hTW`), proved in `FindMono.lean`:
  ```lean
  theorem Choice.find_start_ge (kind : MatchKind) (needles : Array ByteArray) (c : Prefilter.Choice)
      (hc : Prefilter.Choice.new kind needles = some c) (hay : ByteArray) (span sp : Span)
      (hsz : hay.size < USize.size)
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
      (h : c.find hay span = some sp) : span.start ≤ sp.start := by
    sorry
  ```
  and says `hmono` is discharged by it (for `Core`'s `pre`, which is `Prefilter.new`, whose `find` is the choice's; for `Pre.fromAlternationLiterals`'s prefilter, `Choice.new` too).
- **Y: as worded.** P20.16 as PR-36 option A prints it; `hmono` for every `hay` is then a hypothesis P20.19 cannot supply for the memchr prefilters, so P20.19 cannot use conjuncts 2 and 3: the caches
  `CacheOf` keeps would not be known to satisfy `Inv`, and the closing theorems (which need `Inv` of an arbitrary cache of the regex) would lose their route. Not recommended.

**What each changes.** *X*: PLAN.md P20.16's statement (`hmono` and two conjuncts, one more hypothesis each), P20.19's `CacheOf` (four constructors) and its "How" (`hsz` of the input; `Choice.find_start_ge`);
the proofs of P20.15's tasks that carry `hmono` get the bound as one more hypothesis. *Y*: P20.19's "How" only, and the loss above. Nothing in the port in either.
Until Q-54 is answered P20.16 and P20.19 wait: their statements are not changed yet, so PR-36's option A is applied once, after this answer.

### PR-40 P20.18's hypothesis `hun` is false past the haystack's end for a pattern that matches the empty string: P20.19 cannot supply it (2026-11-28, session 325, status: accepted, A-48, option A)

**What is wrong.** PLAN.md P20.18 prints `DFA.trySearchFwd_spec` with the hypothesis
`(hun : ∀ (hay : ByteArray) (hs s0 e : Nat) (pid : PatternID), hs ≤ s0 → (NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s0 e ↔ ∃ s, s0 ≤ s ∧ NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e))`.
P20.19 is to get it from `compile_spec` (P20.19's "How": `compile_spec` "gives the hypotheses (`NFA.WF`, `StartsAnchored`, `hun`)").
For the NFA `compile` builds from a pattern that matches the empty string, `hun` is false when `e` is past the haystack's end, so
P20.19 cannot supply it for such a pattern, and P20.18 says nothing about its NFA. It is PR-32's finding again: A-47 corrected
`compile_spec`'s unanchored conjunct (P20.14), and P20.18 states the same fact at the level of the NFA in a hypothesis of its own,
which PR-32 did not name. Found by the coordinator in session 325, while checking the A-47 sessions.

**Counterexample** (`.lake/p20/coord/Hun.lean`, output `Hun.out`, run with `lake env lean`; `reach` is the decidable form of
`NFA.Path` in `Tests/RegexSpec.lean`). The pattern `""` (`Hir.empty`), compiled as `Core` compiles it (`utf8 := some false`,
every capture), the empty haystack, `hs = s0 = 0`, `e = 1`, `pid = 0`.
- Left side: from `startUnanchored` at 0 the NFA reaches its match state only at 0 (the prefix `(?s-u:.)*?` moves only by reading a
  byte): false.
- Right side: from `startAnchored` at `s = 1` the match state is reached by epsilon moves at 1 (no byte is read): true.
- `Hun.out` lists every case (haystacks of 0 and 1 bytes, `s0` up to one past the end, `e` up to three past) where the two sides
  differ: each has `e` past the end. With PR-32's bound on the right side (`s = s0 ∨ s ≤ hay.size`) the two sides agree in every case
  run.
- It follows from the printed `compile_spec` as A-47 corrected it: its anchored conjunct gives the right side (`Matches.empty` holds at
  every position), and its unanchored conjunct refutes the left.

**The port is not at fault**, as in PR-32: the prefix reads bytes, as rg's does.

**Options.**
- **A (recommended).** PR-32's bound in `hun`: its right side becomes
  `∃ s, s0 ≤ s ∧ (s = s0 ∨ s ≤ hay.size) ∧ NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e`. P20.19 derives it from
  `compile_spec`'s corrected unanchored conjunct and its anchored conjunct. P20.18's proof reads `hun` for the positions of a valid
  input (`s0 ≤ input.end ≤ hay.size`), where the bound costs nothing (the task confirms it).
- **B.** As PR-32's option B: `hun` takes `e ≤ hay.size →`.

**What each changes.** PLAN.md P20.18's printed statement (the right side of `hun`) and the text that says where P20.19 gets it.
Nothing in the port; no check changes (no `regex-spec` check runs `hun` past the end). Until Q-55 is answered P20.18 waits (it waits for
P20.17's tasks as well).

### PR-41 `Builder.build_spec` (P20.13q) is false for a builder of more than 2^32 start patterns (2026-11-28, session 333, status: accepted, A-48, option A)

**What is false.** PLAN.md P20.13q prints `Builder.build_spec`. Its last conjunct says: for every `k < b.startPatterns.size` there is `sid` with
`nfa.startPattern (PatternID.newUnchecked k) = some sid` and `∀ hay hs pid s e, NFA.AcceptsFrom nfa hay hs sid pid s e ↔ Builder.Accepts b.lookMatcher hay hs b.states b.startPatterns[k] pid s e`.
It fails for a builder with more than `2^32` start patterns. The other four conjuncts (`NFA.WF`, `patternLen`, the anchored and the unanchored language) are not affected.

**Counterexample** (argued, not run: the builder is too large to build, `2^32 + 1` start patterns of 4 bytes each; the facts it rests on were run in `.lake/p20/P20.13q/Evidence.lean`, output `Evidence.out`).
- `PatternID.newUnchecked k = ⟨k.toUInt32⟩` (`Util/Primitives.lean:36,74`: "an out-of-range value wraps to 32 bits"), so `(PatternID.newUnchecked (2^32)).asUsize = 0`
  (`#eval` prints `0`, and `(PatternID.newUnchecked (2^32 + 1)).asUsize` prints `1`; `PatternID.LIMIT` prints `2147483647`), and `nfa.startPattern pid = nfa.startPatterns[pid.asUsize]?`
  (`rfl`, `Nfa.lean:192`). So for `k = 2^32` the conjunct reads `nfa.startPatterns[0]?`.
- The builder: `b := { states := #[.fail, .match p], startPatterns := (Array.replicate (2^32 + 1) StateID.ZERO).set! (2^32) (StateID.newUnchecked 1) }` (any `p`), `patternId := none`, `captures := #[]`,
  `a := u := StateID.ZERO`. State 0 is `fail` (accepts nothing); state 1 is `match p`. Start pattern 0 is state 0, start pattern `2^32` is state 1.
- Every hypothesis of `build_spec` is met: `b.build a u = .ok nfa` (`build` has no check on `startPatterns.size`: it maps them through `rm` and stores them, `build_shape`'s `nfa.startPatterns = b.startPatterns.map ..`;
  `setCaptures #[]` succeeds; `patternId = none`); `Closed` and `GotoEnds` (no state has a successor or a `goto`); `hsz` (2 states); `SparseSorted` (no sparse state); `ha`, `hu` (`a = u = 0 < 2`);
  `hsp` (every start pattern is `0` or `1`, below 2).
- The conjunct with `k = 2^32`: the `sid` the left side can name is `nfa.startPatterns[0]` (the image of state 0), the NFA's `fail` state, which accepts nothing, and the right side is
  `Builder.Accepts … (StateID.newUnchecked 1) …`, which holds at `pid = p`, `s = e` (`Path.refl`, `match p`). The two differ.

**Why, and the port is not at fault for the builders the compiler makes.** The wrap is `newUnchecked`'s. `Builder.build` has no check on the count of
start patterns (Rust's has none either). `Builder.startPattern` has one: it runs `PatternID.new self.startPatterns.size` and throws `tooManyPatterns` above `PatternID.MAX` (`Builder.lean:214`), and every start pattern
the compiler pushes goes through it, so a builder that `compileStarts` hands to `build` has at most `PatternID.MAX + 1 = PatternID.LIMIT = 2147483647 ≤ 2^32` start patterns. Below `PatternID.LIMIT`,
`(PatternID.newUnchecked k).asUsize = k` (checked in `Evidence.lean`: `patternID_newUnchecked_asUsize`, the copy of `Builder.lean`'s `stateID_newUnchecked_asUsize`). This is PR-35's finding again, for the count of patterns instead of states.

**Options.**
- **A (recommended).** Add `(hpn : b.startPatterns.size ≤ PatternID.LIMIT)` after `hsz` in `Builder.build_spec` (P20.13q). P20.13t proves it of the compiler's builders with **one more printed theorem**, next to
  `Compiler.compileStarts_size` (the `Within`-style route of `compileStarts_size`'s "How": `Builder.startPattern` is the only operation that pushes a start pattern, and it checks `PatternID.new` first):
  ```lean
  /-- A `compileStarts` that succeeds from a builder of at most `PatternID.LIMIT` start patterns leaves one of at most
  `PatternID.LIMIT`: every start pattern it pushes goes through `Builder.startPattern`, which checks `PatternID.new` first
  (PR-41). -/
  theorem Compiler.compileStarts_patterns (comp : Compiler) (exprs : Array Hir) {b0 b : Builder} {a u : StateID}
      (hb0 : b0.startPatterns.size ≤ PatternID.LIMIT) (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
      b.startPatterns.size ≤ PatternID.LIMIT := by
    sorry
  ```
  Both blocks (this one and `build_spec` with `hpn`) were typechecked with `sorry` in `.lake/p20/P20.13q/Stmts.lean` (P20.13q to P20.13t's blocks, `Stmts.out`: `declaration uses 'sorry'` only).
- **B.** Weaken the last conjunct to `∀ k (hk : k < b.startPatterns.size) (hl : k < PatternID.LIMIT), …`. It adds no hypothesis, but it does not spare P20.13t the theorem: P20.14's per-pattern conjunct
  (`PatternID.newUnchecked pid` for every `pid < hirs.size`) needs `hirs.size ≤ PatternID.LIMIT`, which comes from the same `startPattern` check. So B weakens `build_spec` and still needs `compileStarts_patterns`.

**What each changes** (option A). PLAN.md P20.13q: the printed statement (one hypothesis), its "How" (one sentence: `hpn` is passed on to the pattern conjunct, `patternID_newUnchecked_asUsize`). P20.13t: the printed block (the new theorem after
`compileStarts_size`), its "How" (a sentence and the route), its "Run first" (a `compileStarts_patterns` check next to `compileStarts_size`'s, trivially true of the corpus, in `Tests/RegexSpec.lean`: the coordinator's text). P20.14: the printed statement does not change; its proof
reads `hpn` from `compileStarts_patterns` through `compile_eq` (a clause in its text). P20.13r, P20.13s, P20.17d (`compile_size` is `compileStarts_size`'s consequence, not `build_spec`'s), P20.16, P20.19: unchanged
(`/usr/bin/grep -n build_spec PLAN.md`: only P20.13q, P20.13t and the summary lines 22767 and 23294). Option B: P20.13q's last conjunct, and P20.13t and P20.14 as in A. Nothing in the port. Until Q-56 is answered P20.13q waits
(P20.13r to P20.13t do not depend on its proof, only on its statement's `Builder.Accepts`; P20.14 waits for all of them).

### PR-42 `Cache.Ok` admits the quit ID on a byte that is not a quit byte: P20.17g's `DFA.nextState_spec` is false as printed (2026-11-28, session 335, status: accepted, A-48, option A)

**What is false.** `Cache.Ok` (PLAN.md P20.17g's "Definitions"; compiled in session 310 in
`LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean`) says of a known table entry of a row past the sentinels (`trans_ok`) that it is
unknown, or the quit ID for a class of quit bytes, or (third disjunct) an ID `j` with `Cache.IdOk dfa c j` whose state is
`succState` of the source on some unit of the class. `Cache.IdOk` allows the quit tag on the quit sentinel's own ID, and that
row holds `State.dead`; so when the real successor is the dead state, the third disjunct admits the quit ID on a byte that is
not a quit byte. P20.17g's `DFA.nextState_spec` concludes, from `Cache.Ok`, `dfa.quitset.contains b = false → j.isQuit = false`
for the ID `nextState` returns, and `nextState` returns a known entry as it is: the conclusion fails for such a cache. P20.17i's
`trans_res` (written in session 334) reads the same entry and is not provable from `Cache.Ok` either.

**Counterexample** (session 334's `.lake/p20/P20.17/AdvH.lean` item 8; re-run by the coordinator in session 335 as
`.lake/p20/coord/CacheOkQuit.lean`, output `CacheOkQuit.out`). The lazy DFA for `a` (no prefilter, no start specialization), the
haystack `abxx`. After three `nextState` calls from the forward start state, the entry of the state after the match on `x` is the
dead ID; set it to the quit ID. `cacheOkB` (the decidable `Cache.Ok` of `Tests/RegexSpec.lean`) returns `""` (every clause holds),
`x` is not a quit byte, and `nextState` on that state and `x` returns an ID with the quit tag.

**The port is not at fault.** The port writes the quit ID only on the quit bytes' classes (`quit_ok`: `pushState` sets them), and
a transition it computes is the ID of the computed state: the dead ID for the dead state, never the quit ID. The invariant
`Cache.Ok` is too weak, not the cache.

**Options.**
- **A (recommended).** `trans_ok`'s third disjunct also says the entry is not the quit ID:
  `(c.trans[i * dfa.stride + cls]!).isQuit = false ∧ Cache.IdOk dfa c (c.trans[i * dfa.stride + cls]!) ∧ …`. The printed theorems
  stay as printed (`nextState_spec`, `trans_res` and the rest of P20.17g to P20.17o). The preservation lemmas of P20.17g
  (`Cache.Ok` kept by every operation) prove the extra clause: a computed entry is the ID `addState` returns, which has no quit
  tag. Changes: `Cache.Ok` in `Hybrid/Dfa.lean` (one clause; no proof uses it yet), P20.17g's "Definitions" text, `cacheOkB` in
  `Tests/RegexSpec.lean` (the clause in decidable form: the checks that call it keep their counts and floors, since the port never
  writes such an entry), and P20.17i's text (the finding resolved). Nothing in the port.
- **B.** Weaken the conclusions instead: `nextState_spec` and `trans_res` give, for a non-quit byte, a quit ID only with the dead
  state. Every later use (`step_rep`, the loop's tags in P20.17h to P20.17o) then has a case more. Not recommended.

Until Q-57 is answered P20.17g (`nextState_spec`) and P20.17i's `trans_res` wait. Found by session 334, which did not stop for it
(Phase 13 rule 2 asks a session to stop); the coordinator wrote it up.

### PR-43 `Rep` does not say the prefix loop state is gone after a match: P20.17c's `next_rep` is false as printed with A-47's `Rep` (2026-11-28, session 336, status: accepted, A-48, option N1)

**What is false.** `next_rep` (PLAN.md P20.17c, printed there) with `Rep` as A-47 left it (the field `prefix_last` added, nothing else). `Rep` lets a state `S` hold the
prefix's loop state (`nfa.prefixState`) after a match has been recorded (`mat ≠ none`): `alive` is only "no match yet means the loop state is in `S`", and `ids` filters the prefix
states out. From such an `S`, `next` steps the loop state (it reads any byte), which appends the closure of the unanchored start with the start `k + 1`; the recorded match's start `r`
is then smaller than that start, and `Rep.record` (`∀ t ∈ th, t.2 ≤ r`) fails for every thread list. Session 315's enumeration (PR-38) took `mat = none` only, and so did not see it.

**Counterexample** (`.lake/p20/P20.17c2/p2/Weird2.lean`, `Weird2.out`, run with `lake env lean`; the coordinator re-ran it). The hand NFA `prefix-by-hand` of `Tests/RegexSpec.lean`
(`nfaWfB`, `prefixShapeB`, `lookSummaryB` true; `startAnchored` 2, `startUnanchored` 0): 0 `binaryUnion 2 1`, 1 `byteRange 0..255 -> 0` (the loop state), 2 `byteRange 'a' -> 3`,
3 `match`. Haystack `aba`, `k = 2`, `anch = false`, leftmost-first. `S` is the state with ids `[1]` (the loop state alone; `[0, 1]` gives the same), `mat = some (HalfMatch.new 0 1)`,
`rs = some 0`, `th = []`. `repB` at `k = 2` is `""` (`Rep` holds: `ids` filters state 1 out, `alive` is vacuous, `record` is the match `[0, 1)` of `a` with `1 < 2` and no thread, `covers`
and `accounted` hold through `rs`, `prefix_last` holds: `recomp` is `[1]`). `next` on `a` gives the ids `[0, 2, 1]`, not a match state, so `mat' = mat` and `rs' = rs`, and `repB` at
`k + 1 = 3` is `"record"`: state 2 can only have the start 3 (a path from `startAnchored` to `(2, 3)` is the empty path from `(2, 3)`: state 2 is not reachable from any smaller
position's byte step), and `record` needs every thread's start `≤ 0`. No `th'` and `rs'` make `Rep` hold, so `∃ th' rs', Rep …` is false while every hypothesis of `next_rep` holds (`hv`,
`hno`, `hsa` (two starts: vacuous), `hanch`, `hk`, `hq`, `hs1`, `hs2`, `hstack`, `hrep`). The compiler's NFA of `a` (`Enum2.lean`'s configuration: `whichCaptures := none`, `utf8 := false`: four states, the same ids `[1]` and `[0, 1]`, ids `[0, 2, 1]` after the step) fails the same way on `aba` and on `aab` at `k = 2` (`Enum2.out`).

**How wide** (`Enum2.lean`, `Enum2.out`; `.lake/p20/P20.17c2/p2/`). Every ordered list of up to 3 distinct non-capture states of the 8 hand NFAs and of the compiled `a`, `ab`, `a|b`, `a*b`,
`(?:a|b)c`, `^a`, `\ba`, `a$`, on short haystacks, every `k`, and `mat` ranging over none and over every match `(pid, s, e)` of the haystack with `e < k` (`rs = some s`), with `Rep` at `k`
(`repB` `""`): the failures of `Rep` at `k + 1` are 4 for each of `prefix-by-hand`, `prefix-look-capture`, `a`, `a|b` and `\ba` and none for the other 11, and **every failure has `mat ≠ none` and
the loop state in `recomp nfa S u`** (`matNone=0`, `prefixOut=0` in every row). With `mat = none` no failure: PR-38's field `prefix_last` is enough there.

**The real DFA.** It never has the loop state after a match: a match state breaks `next`'s loop before the loop state (`prefix_last`: it is last in `recomp`), so the state `next` makes has no
prefix state at all (the roots are targets of the states before the match; no non-prefix state leads to a prefix state, `PrefixShape`), and every later state descends from it. Session 334 wrote this as
`FwdInv.noprefix` (P20.17h: `mat.isSome → nfa.prefixState ∉ S.decode.ids`, for `anch = false`) and said `Rep` does not say it. It is a gap in `Rep`, not a port bug.

**Options.**
- **N1 (recommended): a field of `Rep`, as A-47 did for PR-38.** `next_rep` stands as printed. The last field of `structure Rep`:
  ```lean
  noprefix : nfa.startAnchored ≠ nfa.startUnanchored → mat.isSome = true →
    nfa.prefixState ∉ recomp nfa S (unitAt input.haystack k)
  ```
  with a doc comment ("after a recorded match, with an unanchored prefix, `recomp` does not hold the prefix's loop state"). `recomp`, not `S.decode.ids`, on purpose: a state with `startUnanchored` in its ids and a look
  that became true re-closes to the loop state. Checked (`Enum3.lean`, `Enum3.out`: the same enumeration, only the states with `Rep` and the field at `k`, and the field also required at `k + 1`): **0 failures** in all 16 NFAs.
  **What changes:** `structure Rep` and its doc comment in `LeangrepProofs/RegexAutomata/Util/Determinize.lean` (one field at the end; the module must be recompiled and `nextTail_match_state` and `nextTail_match_option` checked, as in session 324);
  `repB` in `Tests/RegexSpec.lean` (the case `"noprefix"`, like `"prefix_last"`; every check that calls it keeps its count and floor, since the DFA never builds such a state: a count before and after, as session 324 did); P20.17c's `Rep` bullet and the
  "How" of `next_rep` (one clause: with a recorded match the loop state is not in `recomp`, so no root is a prefix root and the new state has no prefix state, hence the field at `k + 1`). **P20.17e `startBuilder_rep`:** the start state's `mat` is `none`, the field is vacuous (a clause in its "How"). **P20.17f `rep_equiv`:** `State.Equiv` gives
  `recomp nfa T u = recomp nfa S' u`, so the field moves over unchanged (a clause in its "How"). **P20.17i `step_rep`:** takes `next_rep`; the printed statements are unchanged; `FwdInv.rep` now carries the field, which makes `FwdInv.noprefix` (about `decode.ids`) a
  consequence for the loop state when `mat.isSome` (`decode.ids ⊆ recomp`); it can stay as printed. P20.17h to P20.17o: no printed statement changes. Nothing in the port.
- **N2: a hypothesis on `next_rep` only** (PR-38's option C): `(hnp : nfa.startAnchored ≠ nfa.startUnanchored → mat.isSome = true → nfa.prefixState ∉ recomp nfa S (unitAt input.haystack k))`. `Rep` is untouched, but `next_rep`'s conclusion then
  does not give the field back at `k + 1`, so `step_rep` has to prove `hnp` at every step from `FwdInv.noprefix`, which says `prefixState ∉ S.decode.ids` and not `∉ recomp`: the two differ for a state that holds `startUnanchored` and re-closes
  (`recomp` adds the loop state), so `FwdInv.noprefix` would have to be strengthened to `recomp` or to `isPrefixState`, and its preservation proved separately in P20.17i. More work, the same truth. Not recommended.

Until Q-58 is answered the tasks that state `Rep` pieces of `next_rep` (P20.17c2's part 2, items `next_threads`, `next_record` and the assembly) and P20.17c wait; the tasks whose statements do not mention `Rep` do not. Found by session 336 (P20.17c2's part 2).

### PR-44 P20.17c15's `behindLook_sound` and `epsStep_agree` lack a hypothesis each: `lookSetAny` is not tied to the look states, and the NFA's size is not bounded (2026-11-29, session 343, status: accepted, A-48, option A)

**First finding: what is false.** `behindLook_sound` (PLAN.md P20.17c15, printed there): for every `NFA` with `nfa.reverse = false`, `input.haystackStart ≤ k`, `k < input.haystack.size` and `hq`
(`nfa.lookSetAny.containsWordUnicode = true → input.haystack[k]! < 0x80`), every look state `q` with look `l` whose look `behindLook nfa input.haystack[k]!` holds has `l` true at `k + 1`.
`behindLook` is gated by the summary field `lookSetAny`, and `hq` is gated by the same field, but nothing in the statement says the summary holds the look of every look state.

**Counterexample** (`.lake/p20/P20.17c15/Counter.lean`, `Counter.out`, run with `lake env lean`; the coordinator re-ran it). `nfaU` is the compiler's NFA of `\b{start-half}a`
and `nfaA` the compiler's NFA of `(?-u:\b{start-half})a`; `nfaX := { nfaU with lookSetAny := nfaA.lookSetAny }`, an NFA the compiler would not build. Haystack `"éa"` = `[195, 169, 97]`,
`k = 1` (`hay[1]! = 0xA9`, the end of `é`, not a word byte). Every hypothesis holds: `hrev` (`nfaX.reverse = false`), `hhs` (`0 ≤ 1`), `hk` (`1 < 3`), and `hq` is vacuous
(`nfaX.lookSetAny.containsWordUnicode = false`, `containsWord = true`). The NFA's one look state has the look `wordStartHalfUnicode`. `behindLook nfaX 0xA9` holds it (the byte is no word byte
and `containsWord` is true, so it inserts both half-start looks) and `nfaX.lookMatcher.matches .wordStartHalfUnicode hay 2 0` is `false` (the character before position 2 is `é`, a word character).
Output: `("Leangrep.RegexSyntax.Hir.Look.wordStartHalfUnicode", true, false)`.

**Why.** The statement quantifies over any `NFA` and never says that `lookSetAny` holds the look of every look state (`NFA.LookSummary`). The compiler's NFAs have it (`NFA.add` maintains it: P20.17d proves it),
so for them a `wordStartHalfUnicode` look state puts `containsWordUnicode` in `lookSetAny` and `hq` then gives an ASCII byte; the other seven looks `behindLook` can hold (`startLF`, `startCRLF`,
`wordStartHalfAscii` and the half-start Unicode one when the byte is ASCII) need no summary. Only the Unicode half-start look, when `lookSetAny` has an ASCII word look and no Unicode one, breaks it. Not a bug of the port.

**Second finding: `epsStep_agree` has no `hsz`.** `epsStep_agree` (P20.17c15, printed there) reads `hx : x ∈ S.decode.ids` and needs `x` to be one of the builder's `ids` (the list `State.Ok` names), whose look states'
looks are in `lookNeed`. `State.decode_ids_addNfaStateIds` gives `S.decode.ids = ids` only when every id is below `StateID.LIMIT`; `State.Ok` gives only `x.asUsize < nfa.states.size`, and the statement has no
`hsz : nfa.states.size ≤ StateID.LIMIT`. `addNfaStateId` writes an id as the `Int32` delta from the previous one and `iterNfaStateIds` clamps a negative sum to 0 (`toNatClampNeg`), so an id at or above `StateID.LIMIT` (2^31 - 1) decodes
as 0. `.lake/p20/P20.17c15/Decode.lean`, `Decode.out`: a state built from the ids `[3, 2147483653]` has `decode.ids = [3, 0]`. For an NFA of more than 2^31 states (not buildable in practice, but a value in logic, as in PR-35 and PR-36), 0 can be in
`decode.ids` without being in `ids`, and its look need not be in `lookNeed`: the statement cannot be proved without `hsz`. Argued, not run (no NFA of that size can be evaluated), as PR-35 and PR-36 were. Every sibling theorem of the
module (`recomp_eq_fold`, `recomp_blocks`, `recomp_last`, ...) carries `hsz`.

**Options.**
- **A (recommended): `(hsum : nfa.LookSummary)` in `behindLook_sound`, after `k`, and `(hsz : nfa.states.size ≤ StateID.LIMIT)` in `epsStep_agree`, after `hS`.** `behindLook_sound`:
  ```lean
  theorem behindLook_sound (nfa : NFA) (input : Input) (k : Nat) (hsum : nfa.LookSummary) (hrev : nfa.reverse = false)
      (hhs : input.haystackStart ≤ k) (hk : k < input.haystack.size)
      (hq : nfa.lookSetAny.containsWordUnicode = true → input.haystack[k]! < 0x80) :
      ∀ q l n, nfa.state q = .look l n → (behindLook nfa input.haystack[k]!).contains l = true →
        nfa.lookMatcher.matches l input.haystack (k + 1) input.haystackStart = true
  ```
  and `epsStep_agree`:
  ```lean
  theorem epsStep_agree (nfa : NFA) (input : Input) (k : Nat) (S : State) (x y : StateID)
      (hS : S.Ok nfa) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary) (hlook : LookOk nfa input k S)
      (hx : x ∈ S.decode.ids)
      (hng : ((lookAfter nfa S (unitAt input.haystack k)).subtract S.lookHave |>.intersect S.lookNeed).isEmpty = true) :
      nfa.EpsStepL S.lookHave x y ↔ nfa.EpsStep input.haystack input.haystackStart k x y
  ```
  (both typechecked as statements: `.lake/p20/P20.17c15/OptA.lean`; the proof of the first is the case split of the "How", with `hsum` used only for the Unicode half-start cases; the second uses `hsz` for `State.decode_ids_addNfaStateIds`).
  `epsStep_agree` already has `hsum`, and `look_step` (P20.17b1) has it; the task that assembles `next_rep` takes both `hsum` and `hsz` among `next_rep`'s hypotheses (PLAN.md P20.17c2), so it supplies them.
  **What changes:** one binder in each of the two statements of P20.17c15's statement block and the adversarial-inputs lines that break them (an NFA with a `lookSetAny` that does not summarize its look states; an NFA of more than 2^31 states);
  P20.17c15b (the split part that holds both theorems). Nothing in the port.
- **B: for `behindLook_sound`, a hypothesis on the look states only** (`epsStep_agree` takes `hsz` in either option), e.g. `(hu : ∀ q n, nfa.state q = .look .wordStartHalfUnicode n → nfa.lookSetAny.containsWordUnicode = true)`: weaker than `LookSummary`, but it names one look and
  the assembly would prove it from `hsum` anyway. Not recommended.

Until Q-59 is answered P20.17c15b (`behindLook_sound`, `epsStep_agree`) waits; P20.17c15a (`epsReachL_sound`) does not. Found by session 343 (P20.17c15).

### PR-45 `start_look` and `startBuilder_rep` (P20.17e) are false for an input whose start is past the haystack's end (2026-11-29, session 345, status: accepted, A-48, option A)

**What is false.** Both theorems of P20.17e's statement block (PLAN.md P20.17e) that take `hv : input.Valid` and read `input.start`: `start_look` (the look facts: `LookOk nfa input input.start S` for the start state) and `startBuilder_rep` (the field
`Rep.pos_range : input.start ≤ k ∧ k ≤ input.end` at `k = input.start` needs `input.start ≤ input.end`; PROGRESS.md session 344 had flagged it). `setLookbehindFromStart_wf`, `startBuilder_spec` and `startBuilder_universal` (P20.17e1) do not mention an input.

**Counterexample** (`.lake/p20/P20.17e2/Counter.lean`, `Counter.out`, run with `lake env lean`). `nfa` is the compiler's NFA of `$` (`utf8 := some false`, no captures; `lookSetAny.bits = 2`: it holds `.end`; no Unicode word look, so `hq` is vacuous), the haystack `"ab"`
(size 2), `haystackStart = 0`, the span `⟨3, 2⟩` (start = size + 1 = end + 1). `input.Valid` holds (`end_le : 2 ≤ 2`, `hs_le : 0 ≤ 3`, `size_lt`), `hrev`, `hwf`, `hsz`, `hsum`, `hset`, `hstack`, `hid` hold. The byte before the search is `haystack[2]! = 0` (out of range, the default).
The start state `S` of `startBuilder` has `S.lookNeed.isEmpty = false` and `lookOkB nfa hay 0 3 S` (`Tests/RegexSpec.lean:1692`, the decidable `LookOk`) is `false` (also for start 5; true for start 2 = size). `unitAt hay 3` is `.eoi 0` (3 ≥ size), so `lookAfter` holds `.end`,
but `LookMatcher.matches .end hay 3 0 = (3 == hay.size)` is `false`: the statement says `true ↔ false`.

**Why.** `Input.Valid` (`LeangrepProofs/RegexAutomata/Nfa/Thompson/Nfa.lean:91`) has `end_le`, `hs_le`, `size_lt` and no `start ≤ end`; `Input.setSpan` (`Leangrep/RegexAutomata/Util/Search.lean:100`) accepts `span.start ≤ span.end + 1` ("a start one past the end means the search is done").
So start = end + 1 = size + 1 is a value of a valid input; the unit at a position past the size is `.eoi`, the look matcher's `end` is exact equality with the size.

**What the port does** (`.lake/p20/P20.17e2/Reach.lean`, `Reach.out`). A search with `input.start > input.end` never builds a start state: `Search.findFwd` (`Leangrep/RegexAutomata/Hybrid/Search.lean:309`) and `findRev` (`:387`) return `none` first when `input.isDone`
(`span.start > span.end`, `Util/Search.lean:129`); `DFA.trySearchFwd` (`Search.lean:398`) reaches `startStateForward` (`initFwd`, `:67`) only through `findFwd`, and `Hybrid.Regex.trySearch` (`Hybrid/Regex.lean:114`) and `Core.search`, `searchHalf`, `isMatch`
(`Meta/Strategy.lean:258` to `:273`) only through `trySearchFwd`; the prefilter strategy returns at `isDone` too (`Strategy.lean:371`). `#eval`: the DFA of `$`, haystack `"ab"`, spans `⟨3,2⟩`, `⟨5,2⟩`, `⟨1,0⟩`: `isDone = true`, `ok none`, the cache keeps its 3
initial states (no start state added); span `⟨2,2⟩`: `isDone = false`, `ok (some ⟨pid 0, 2⟩)`, 5 states. So the port is right and **P20.18's statement stays true** for every input: only the two start lemmas lack the hypothesis, as they take the input without the search's guard. Nothing in the port.

**Options.**
- **A (recommended): `(hse : input.start ≤ input.end)` in `start_look` and `startBuilder_rep`, after `hv`.** One hypothesis serves both: `start_look` needs `input.start ≤ input.haystack.size` (`Nat.le_trans hse hv.end_le`: the byte before is in range, `unitAt` is `.u8` or `.eoi` exactly at the size), `startBuilder_rep` needs `input.start ≤ input.end` itself (`pos_range`).
  P20.18's proof supplies it from the early return: `trySearchFwd_spec`'s second conjunct splits on `input.isDone` (`span.start > span.end`); when it is true, `findFwd` returns `none` before any start state (so `Inv` is kept and the answer `none` is right: an `InputMatch` has `input.start ≤ s ≤ e ≤ input.end`,
  so none exists), and when false, `¬ (span.start > span.end)` is `hse`. Both statements typechecked with `hse` (`.lake/p20/P20.17e2/OptA.lean`, `OptA.out`: only `declaration uses sorry`):
  ```lean
  theorem start_look (nfa : NFA) (input : Input) (nfaStartId : StateID) (stack : Stack) (set : SparseSet)
      (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hsum : nfa.LookSummary)
      (hrev : nfa.reverse = false) (hv : input.Valid) (hse : input.start ≤ input.end) (hid : nfaStartId.asUsize < nfa.states.size)
      (hset : set.Wf nfa.states.size) (hstack : stack.items = #[])
      (hq : ...unchanged...) : LookOk nfa input input.start (startBuilder ...).1.toState
  theorem startBuilder_rep (nfa : NFA) (input : Input) (anch : Bool) (stack : Stack) (set : SparseSet)
      (hwf : nfa.WF) (hsz : nfa.states.size ≤ StateID.LIMIT) (hpre : nfa.PrefixShape) (hsum : nfa.LookSummary)
      (hrev : nfa.reverse = false) (hv : input.Valid) (hse : input.start ≤ input.end) (hno : input.anchored = .no) (hsa : nfa.StartsAnchored)
      (hanch ...) (hq ...) (hset ...) (hstack ...) : ∃ th, Rep ... 
  ```
  **What changes:** one binder in each of the two printed statements (P20.17e's statement block, P20.17e2, P20.17e3), the sentence in P20.17e's hypotheses paragraph naming `hv`, and the later tasks that call them (P20.17h to P20.17o, P20.18: they take `hse` from the `else` branch of `findFwd`'s `isDone` test). Nothing in the port.
- **B: strengthen `Input.Valid` with `start_le : input.start ≤ input.end`.** It would serve every theorem that takes `hv`, but `Input.Valid` is used by 18 lines of `LeangrepProofs` (`Nfa.lean`, `PikeVM.lean`, `Dfa.lean`, `Strategy.lean`) and by 13 lines of printed statements in PLAN.md (`/usr/bin/grep -c 'hv : .*Valid' PLAN.md`); it would exclude the done-state span `⟨end + 1, end⟩` that `setSpan` accepts from every theorem that takes `hv` (not checked which of them
  cover the searches' early return), and every later proof would have to supply it. Not recommended.

Until Q-60 is answered P20.17e2 (`start_look`) and P20.17e3 (`startBuilder_rep`) wait. Found by session 345 (P20.17e2); the route for `start_look` of PROGRESS.md session 344 stands (it needs only `input.start ≤ input.haystack.size` from `hse`).

### PR-46 P20.17f's `next_scratch` is false for an NFA of more than `StateID.LIMIT` states: no `hsz` (2026-11-29, session 346, status: accepted, A-48, option A)

**What is false.** `next_scratch` (PLAN.md P20.17f): `(next nfa kind sparses stack S u StateBuilderEmpty.new).1.toState = succState nfa kind S u` under `hwf`, `hS`, `hs1 : sparses.set1.Wf nfa.states.size`, `hs2`, `hstack`, with no bound on `nfa.states.size`. `next_ok`, in the same block, has `hsz`; `next_scratch` does not (the hypothesis ledger of P20.17f says `hwf`, `hsz`, `hsum` are "as in P20.17e").

**Counterexample** (argued, not run: the NFA is too big to build; as PR-36 Finding 1, whose two facts were run: `.lake/p20/P20.15/Evidence1.out` prints the `PANIC … sparse set capacity cannot exceed 2147483647` and capacity `0` for `SparseSet.new (StateID.LIMIT + 1)`, and the `PANIC … 0 exceeds capacity of 0` for an `add` on the default set).
Take a well-formed NFA of more than `StateID.LIMIT` states (e.g. `Array.replicate 2147483648` states with a byte-range state among them), `S` a `State.Ok` state holding that byte-range state, any `u` that it matches, `sparses` two real valid sets of that capacity (`Wf` has no bound: `dense.size = sparse.size = cap`), `stack` empty.
- `succState nfa kind S u` is `next` with `SparseSets.new nfa.states.size`: `SparseSet.resize` panics above the limit and returns the default set (empty arrays), so both sets have capacity 0; `set1.insert nfaId` finds the ID absent, then `add` with `0 < 0` false panics and gives the default set again; `set1` stays empty, so `next` steps nothing and the state it makes has no NFA states.
- `next` with `sparses` (real sets of that capacity) inserts the state's IDs and steps the byte range: the new state holds the range's target. The two states differ, so the equation is false.

**Why.** `NFA.WF` (`LeangrepProofs/RegexAutomata/Nfa/Thompson/Nfa.lean:35`) has no bound on `nfa.states.size`; the compiler stops above it (`tooManyStates`, PR-35), so no NFA the port builds has more states. Every lemma on `epsilonClosure`, `closureFold` and `headOf` (`epsilonClosure_congr`, `closureFold_congr`, `headOf_spec`, `next_head`) takes `hsz` for the same reason.

**Options.**
- **A (recommended): `(hsz : nfa.states.size ≤ StateID.LIMIT)` after `hwf` in `next_scratch`.** Typechecked (`.lake/p20/P20.17f/OptA.lean`, `OptA.out`: only `declaration uses sorry`). Where the users get it: as for `next_ok`, `hsz` comes from P20.17d's `compile_*` (a compiled NFA has at most `StateID.LIMIT` states), through the users of `Cache.Ok` (P20.17g, P20.17h). What changes: one binder in P20.17f's printed block (and in P20.17f3's), nothing in the port.
- **B: another form** (e.g. a `nfa.states.size ≤ StateID.LIMIT` clause inside `hs1`; not recommended: `SparseSet.Wf` is used by every sparse-set lemma).

Until Q-61 is answered P20.17f3 (`next_scratch`) waits; P20.17f2 (`next_ok`), P20.17f4 (`next_class`) and P20.17f5 (`rep_equiv`) do not use it. Found by session 346 (P20.17f).

### PR-47 `compileStarts_size` and `compileStarts_patterns` (P20.13t) are stated for every compiler and HIR: no proof route without hypotheses (2026-11-29, session 360, status: accepted, A-49, option B)

**What is wrong.** `Compiler.compileStarts_size` and `Compiler.compileStarts_patterns` (PLAN.md P20.13t, A-47 and A-48) are true, but they are stated for every `comp : Compiler`, every `exprs : Array Hir` (no `WF`) and every `b0` (no `b0.reverse = false`); P20.17d's `compile_size` likewise. A proof needs an induction over every compiler function, in both directions and on HIRs that are not `WF`: `c` on every `Hir`, `cConcat`, `cRepetition`, `cAltIter`, `Utf8Compiler` including the reverse branch of `cUnicodeClass` (`cUnicodeClassReverseWithSuffix`, whose loop holds `Utf8SuffixMap.hash`/`get`/`set`: session 357 hit the kernel's `deep recursion detected` there and made the framework forward-only, `Builder.PreF`), and `LiteralTrie.compile` on tries that are not well formed (`compile_sub` and `compile_pre` take `WF`). Session 357's framework (`Builder.Pres`, `PresBy`, `PreF`, `RT_F`: the combinators are generic in a reflexive transitive relation `P`, but `Pres` is `PresBy PreF`, and every `_pre` lemma of the compiler (`c_pre`, `cAltSlice_pre`, `LiteralTrie.compile_pre`) takes `hwf` and `hrevc`) therefore proves the printed statements only with those hypotheses added.

**Options.**
- **A: keep the statements.** Build the unconditional framework: the size relation (`s.states.size ≤ StateID.LIMIT → s'.states.size ≤ StateID.LIMIT`) and the pattern-count relation proved for `c` on every `Hir`, forward or reverse, `Utf8Compiler` with the reverse suffix cache, `LiteralTrie.compile` on any trie. Estimate: one session or more; the risk is the reverse loop (the abstract-cache-operations route of session 357 is untried).
- **B (recommended): add the hypotheses the forward framework needs.** The three statements below, typechecked (`.lake/p20/P20.13t/OptB.lean`, `OptB.out`: only `declaration uses sorry`):
  ```lean
  theorem Compiler.compileStarts_size (comp : Compiler) (exprs : Array Hir)
      (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
      {b0 b : Builder} {a u : StateID} (hrev : b0.reverse = false)
      (hb0 : b0.states.size ≤ StateID.LIMIT) (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
      b.states.size ≤ StateID.LIMIT

  theorem Compiler.compileStarts_patterns (comp : Compiler) (exprs : Array Hir)
      (hwf : ∀ h ∈ exprs.toList, h.WF) (hrevc : comp.config.getReverse = false)
      {b0 b : Builder} {a u : StateID} (hrev : b0.reverse = false)
      (hb0 : b0.startPatterns.size ≤ PatternID.LIMIT) (h : comp.compileStarts exprs b0 = .ok ((a, u), b)) :
      b.startPatterns.size ≤ PatternID.LIMIT

  theorem compile_size (comp : Compiler) (hirs : Array RegexSyntax.Hir)
      (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
      (hcomp : comp.compile hirs = .ok nfa) : nfa.states.size ≤ StateID.LIMIT
  ```
  Consumers (`grep compile_size compileStarts_size compileStarts_patterns PLAN.md`): P20.14 (`compile_spec`) reads `compileStarts_size` and `compileStarts_patterns` through `compile_eq` from the cleared builder (`Builder.new.clear` is forward after `setReverse` of `config.getReverse = false`); it has `hwf` and `hrev : comp.config.getReverse = false`. P20.19 (`Regex.searchHalfWith_spec`, `isMatchWith_spec`) has `hwf : ∀ h ∈ hirs.toList, h.WF` and builds a forward `Core` NFA, so it has both. P20.16 (`PikeVM.search_spec`) takes `hsz` as a hypothesis and is unchanged; P20.19 supplies it from `compile_size` with its `hwf`. P20.17d's other four theorems already need `hwf` and `hrevc` (they read `compileStarts_spec`, which has them), so its block takes `hwf`/`hrevc` anyway. **P20.18 does not have them**: `DFA.trySearchFwd_spec` takes `hcomp : comp.compile hirs = .ok nfa` and `hrev : nfa.reverse = false` but no `hwf` on `hirs`; under B its statement gains `(hwfh : ∀ h ∈ hirs.toList, h.WF)` and `(hrevc : comp.config.getReverse = false)` (or a lemma `nfa.reverse = comp.config.getReverse`, from `compile_eq` and `build_shape`, with which `hrev` gives `hrevc`); P20.19, its only user, has `hwf`. What changes: one binder group in each of the three blocks above (P20.13t4, P20.17d), two in P20.18's block, nothing in the port.
- **C: another form** (e.g. split the bound off `compile` itself with a runtime check; not recommended: a port change for a bound `Builder.add` already checks).

Until Q-62 is answered P20.13t4 (these two theorems) waits; P20.13t1 (`Builder.addSpec_size`), P20.13t2 (the goto-chain invariant) and P20.13t3 (`compileStarts_spec`) do not use them. P20.17d's `compile_size` and P20.14's use of the two bounds wait with it. Found by session 360 (P20.13t).

### PR-48 `compile_prefixShape` and `compile_prefixLooks` (P20.17d) are stated for every compiler and HIR (2026-11-29, session 381, status: accepted, A-50, option A)

**What is wrong.** As PR-47 for `compile_size`: the two statements are probably true, but they are printed with only `hcomp : comp.compile hirs = .ok nfa`, for every `comp : Compiler` (reverse or forward, with or without the unanchored prefix) and every `hirs` (no `WF`). Every fact of block A1 they rest on takes hypotheses: `compileStarts_decomp` (`hrevc`, `hpre`), `compileStarts_spec` (`hwf`, `hrevc`, `hpre`), `compile_ok_decomp` (`hrev`), `compile_spec` (`hwf`, `hrev`, `hpre`), and `compileStarts_G` with `Compiler.CLeaves` (the framework behind `compileStarts_size`: `hwf`, `hrevc`). That framework tracks relations between builders, not the references (`ThompsonRef`s) a compile function returns, so it cannot say "no fragment state leads to the prefix's two states". `compileStarts_spec`'s last disjunct says only that the unanchored start is a `unionReverse #[x, y]` (or an `empty` state leading to `a`) and that no goto path from `a` reaches it: nothing about the loop state, nor about a state that is on no goto path from `a`. `PrefixShape`'s last clause (no state but the two prefix states leads to either) and `PrefixLooks` (every look reached from the unanchored start is in `lookSetPrefixAny`, which `intoNfa` computes from the pattern starts) therefore need a new invariant over the compile functions, on every `Hir` and in both directions: the fragment states' targets lie in the fragment or its end (`Builder.Frag.closed`), which exists only under `hwf` and `hrevc`.

**Evidence.** `.lake/p20/P20.17d/Rev.lean` (run with `lake env lean`): with `reverse := true` the compiler gives the same prefix for the pattern `a` (state 0 `binaryUnion 2 1`, state 1 `byteRange 0..255 → 0`), so the statements are probably true for every config. `lookSummary` and `byteSummary` need none of this (they are invariants of `NFA.add` over `Builder.build`'s first loop, for any builder) and stay as printed.

**Options.**
- **A (recommended): add `hwf` and `hrevc` after `hirs`, as `compile_size` has them since A-49.** The two statements below, typechecked (`.lake/p20/P20.17d/OptA.lean`, `OptA.out`: only `declaration uses sorry`):
  ```lean
  theorem compile_prefixShape (comp : Compiler) (hirs : Array RegexSyntax.Hir)
      (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
      (hcomp : comp.compile hirs = .ok nfa) : nfa.PrefixShape

  theorem compile_prefixLooks (comp : Compiler) (hirs : Array RegexSyntax.Hir)
      (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
      (hcomp : comp.compile hirs = .ok nfa) : nfa.PrefixLooks
  ```
  The proof covers `comp.config.getUnanchoredPrefix = false` itself: then the prefix is `cEmpty` and `startAnchored = startUnanchored`, so `PrefixShape` holds vacuously, and `PrefixLooks` reads the closure of `startAnchored`. Consumers (P20.18's `DFA.trySearchFwd_spec`) already have `hwfh` and `hrevc` (A-49), so no other statement changes: nothing in the port.
- **A': A and also `hpre : comp.config.getUnanchoredPrefix = true`**, if the `hpre = false` branch turns out not to be provable cheaply (it needs its own decomposition of `compileStarts`, since `compileStarts_decomp` has `hpre`). Then P20.18 needs `hpre` as well, a new binder in `DFA.trySearchFwd_spec` and its callers, and a config in which the caller builds the NFA without the prefix gets no `PrefixShape` from this task.
- **B: no hypotheses.** New direction-free, WF-free invariants over every compiler function (`c`, `cConcat`, `cRepetition`, `cAltIter`, `Utf8Compiler` with the reverse suffix cache, `LiteralTrie.compile` on any trie), as PR-47's option A: more than one session, with the same risk (the reverse loop).

Until Q-63 is answered P20.17d2 (these two theorems) waits; P20.17d1 (`compile_lookSummary`, `compile_size`, `compile_byteSummary`) does not use them, and P20.17e to P20.17g take `PrefixShape` and `PrefixLooks` as hypotheses. Found by session 381 (P20.17d).

### PR-49 `Cache.new_ok` (P20.17g) lacks a bound on the NFA's size (2026-11-30, session 385, status: accepted, A-50, option A)

**What is false.** `Cache.new_ok` (PLAN.md P20.17g): `Cache.Ok dfa (Cache.new dfa)` for every `dfa` with `dfa.Wf`, with no bound on `dfa.nfa.states.size` (as PR-36 finding 1 and PR-46). `Cache.new` starts from `SparseSets.new dfa.nfa.states.size`, and `Cache.Ok.sparses_ok` asks both sets to be `Wf` for that capacity (`dense.size = cap`).

**Evidence.** `.lake/p20/P20.17g/Eval1.lean` (run with `lake env lean`): `SparseSets.new (StateID.LIMIT + 1)` prints `PANIC … sparse set capacity cannot exceed 2147483647` and its `set1.dense.size` is `0`. For a `dfa` with `dfa.Wf` whose NFA has more than `StateID.LIMIT` states (argued, not run: the NFA is too big to build; `DFA.Wf` says nothing about the NFA's size: it speaks of the stride, the start map, the quit set and the classes), `(Cache.new dfa).sparses` has empty arrays, so `sparses_ok` is false.

**Why.** The compiler stops above the limit (`tooManyStates`, PR-35), so no NFA the port builds has more states; the statement quantifies over all of them. The other statements of P20.17g take `hsz` or a `Cache.Ok` cache.

**Options.**
- **A (recommended): `(hsz : dfa.nfa.states.size ≤ StateID.LIMIT)` after `hdfa`.** Typechecked (`.lake/p20/P20.17g/OptA.lean`, `OptA.out`: only `declaration uses sorry`):
  ```lean
  theorem Cache.new_ok (dfa : DFA) (hdfa : dfa.Wf) (hsz : dfa.nfa.states.size ≤ StateID.LIMIT) :
      Cache.Ok dfa (Cache.new dfa) ∧ (Cache.new dfa).progress = none ∧
        ∀ P, Cache.StartTagged dfa (Cache.new dfa) P
  ```
  Where its users get `hsz`: P20.17o's `fwdOut_new` has `FwdNfa.hsz`; P20.18's `Inv (Cache.new dfa)` has `compile_size` (P20.17d1) through `dfa.nfa = nfa`. (Session 394: `fwdOut_new` did not have it; A-50's addendum adds the binder.) What changes: one binder in P20.17g's printed block (and in the P20.17o text that calls it), nothing in the port.
- **B: another form** (a bound inside `DFA.Wf`; not recommended: `buildFromNfa_wf` would need the compiler's bound, which `buildFromNfa` does not see).

Until Q-64 is answered `Cache.new_ok` (P20.17g2) waits. Found by session 385 (P20.17g).

### PR-50 `Cache.Ok` admits a saved dead state: P20.17g's `Lazy.tryClearCache_spec` is false as printed (2026-11-30, session 385, status: accepted, A-50, option A)

**What is false.** `Lazy.tryClearCache_spec` (PLAN.md P20.17g), first conjunct (`Cache.Pres`), for a cache whose `stateSaver` is `.toSave id State.dead`. `Cache.Ok.saver_ok` only asks `st.Ok dfa.nfa`, and `State.dead.Ok` holds, so such a cache is `Cache.Ok`. `clearCache` empties the tables, `initCache` maps `State.dead` to `deadId`, and then the saved state goes in with `pushState`, which does `statesToId.insert State.dead newId`: the entry `dead_mapped` asks for is overwritten.

**Evidence.** `.lake/p20/P20.17g/Eval1.lean` (`test`, run with `lake env lean`): `c := Cache.new (DFA.new "a")` with `stateSaver := .toSave dfa.unknownId State.dead` (`Cache.Ok`: the new cache is, and the saver clause holds); `tryClearCache` returns `.ok`; it prints `dead_mapped before: true`, `dead_mapped after: false`, `states after: 4`, `saver is saved: true`.

**Why the port is not at fault.** It never saves a dead row: `cacheNextState` saves `current`, a row past the three sentinels, and no such row holds `State.dead` (`addBuilderState` finds `State.dead` in the map and returns `deadId`, so `pushState` is never called for it; `initCache` pushes the sentinels directly). `Cache.Ok` does not say either fact, so neither the saver nor the rows are known not to hold it.

**Options.** (The first version of this proposal, in the session 385 ask, said one clause on the rows suffices. It does not: the cache above has only the three sentinels as rows and the offending saver. Both facts are needed: the saver clause makes the statement true, the rows clause lets `saveState` (in `cacheNextState`) establish the saver clause.)
- **A (recommended): two changes in `Cache.Ok`, both typechecked as definitions (`.lake/p20/P20.17g/OptA.lean`):** a new field `rows_ne_dead` and `saver_ok` with a second conjunct:
  ```lean
  rows_ne_dead : ∀ i, 3 ≤ i → i < c.states.size → c.states[i]! ≠ State.dead
  saver_ok : ∀ id st, c.stateSaver = .toSave id st → st.Ok dfa.nfa ∧ st ≠ State.dead
  ```
  Every operation keeps them: `Cache.new` and `clearCache` have only the three sentinels as rows (`i ≥ 3` is vacuous); `pushState` is reached from `addState` only for a state the map lacks, and `dead_mapped` says it has `State.dead` (so the pushed state is not dead), and in `clearCache` for the saved state, which the saver clause says is not dead; `saveState` stores `getCachedState c current` for a row past 3 (`hcur`), not dead by `rows_ne_dead`; a failed operation leaves the saver as it was.
- **B: only the saver clause** (`saver_ok` as in A, no `rows_ne_dead`). Smaller, and `tryClearCache_spec` is then true, but `cacheNextState_spec` cannot establish it in `saveState` (a row past 3 holding `State.dead` is not excluded), so its statement would need a hypothesis `getCachedState c current ≠ State.dead` (a binder in a printed statement, and P20.17i to P20.17n would have to prove it for the loop's IDs: they have no route without `rows_ne_dead`).
- **C: weaken `dead_mapped`** (the dead state is mapped to a row that holds it, not necessarily `deadId`). Not recommended: `nextState_spec`'s quit exclusion (A-48) and the loop's dead-state exit read `deadId`.

What A changes: `Cache.Ok` in `LeangrepProofs/RegexAutomata/Hybrid/Dfa.lean` (one field, one conjunct; the theorems that read it are P20.17h's two `rep_post_*` and `FwdInv`'s `cache` field, none builds a `Cache.Ok`), `cacheOkB` in the tests (two clauses longer; counts and floors stay), P20.17g's text, and of its nine statements none (the clauses are in `Cache.Ok`). Nothing in the port.

Until Q-65 is answered `tryClearCache_spec` and everything that uses a cache with a saver (P20.17g2) waits. Found by session 385 (P20.17g).

### PR-51 `Cache.Ok`'s `trans_ok` admits an end-of-input successor in a byte class: P20.17i's `trans_res` and P20.17g's `nextState_spec` are not provable (2026-11-30, session 392, status: accepted, A-50, option A)

**What is not provable.** `trans_res` (PLAN.md P20.17i) and, for a known table entry, `DFA.nextState_spec` (P20.17g): both conclude `NextRes` (the state of the entry is `succState` of the source on a *byte* `b'` of `b`'s class that is no quit byte). `Cache.Ok.trans_ok`'s third disjunct only asks `∃ u : Util.Alphabet.Unit, dfa.classes.getByUnit u = cls ∧ (∀ b, u = .u8 b → quitset.contains b = false) ∧ state = succState … u`. `getByUnit (.eoi s) = s.toNat` and `Unit.eoi` carries any `UInt16`, and `next` treats every `.eoi _` as the end of input (`next_eoi`), so for a byte class `cls < alphabetLen - 1` the entry may be the end-of-input successor, which in general is no byte's successor (it passes a look-ahead such as `\z`). The PLAN text of P20.17i ("`u` is a byte: the end of input's class `alphabetLen - 1` is no byte's") assumed `u = .eoi s` implies `cls = alphabetLen - 1`; `Cache.Ok` does not say it.

**Evidence.** `.lake/p20/P20.17i/finding-eoi.md`, `AdvEoi.lean`, `AdvEoi.out` (run with `lake env lean`). Pattern `a\z`; the cache after `startStateForward`, `nextState s0 'a'` (`s1`, the state holding the look) and `Lazy.cacheNextState dfa s1 (.eoi 0)`, which writes `trans[s1 + getByUnit (.eoi 0)]`, the slot of class 0 (the class of byte 0x00; `alphabetLen` is 4). `cacheOkB` says `"trans_ok i=4 cls=0"` (the decidable form allows `.eoi` only when `cls == alen - 1`, stricter than the Lean definition); the `trans_ok` clause as `Cache.Ok` states it (any payload) says `""`; the entry of `s1` on byte 0 is a match ID, not quit, not unknown, and `nextResB dfa c3 S1 0 entry = false`; `nextState s1 0` returns that same entry.

**Why the port is not at fault.** Its only end-of-input unit is `classes.eoi` (`nextEoiState`), whose payload is `alphabetLen - 1`, the last class, which no byte has. The cache the evidence builds calls the internal `cacheNextState` with a unit the port never gives it. `Cache.Ok` (a definition of the specification) does not say the unit is real.

**Options.**
- **A (recommended): one clause in the third disjunct of `trans_ok`**, after the quit clause, as `cacheOkB` already has it (typechecked as a definition: `.lake/p20/P20.17i/OptA.lean`, `Cache.Ok2`):
  ```lean
  (∀ b, u = .u8 b → dfa.quitset.contains b = false) ∧
  (∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1) ∧
  ```
  With `cls + 1 < alphabetLen` (a byte's class) the unit is then a byte. What else changes: `Lazy.cacheNextState_spec` (P20.17g) needs a hypothesis, since it takes any unit `u` with `getByUnit u < alphabetLen` and would write a state for `.eoi s` into a byte class: a binder `(he : ∀ s, u = .eoi s → s.toNat = dfa.classes.alphabetLen - 1)` after `hq` (typechecked, same file; its callers, `nextState` (`u = .u8 input`) and `nextEoiState` (`u = classes.eoi`, payload `alphabetLen - 1`), meet it). `Cache.new_ok` and the other operations keep the clause (`pushState` and `clearCache` write no entry; `setAllTransitions` writes sentinel rows). `nextState_spec` and `nextEoiState_spec` stay as printed. No test change: `cacheOkB` already checks it. Nothing in the port.
- **B: another form**, e.g. `u` is a byte (`∃ b, u = .u8 b ∧ …`) or the class's `eoi` unit (`u = dfa.classes.eoi`): then the eoi row of the table needs its own disjunct (`nextEoiState` writes there), longer than A for the same effect.

**Independent of PR-50 (Q-65)** (a different clause of a different field), but it touches the same definition: the session that applies both makes one edit of `Cache.Ok` (`cacheOkB`'s text is already right for this one).

Until Q-66 is answered `trans_res` (P20.17i2) and `nextState_spec` (P20.17g2) wait. Found by session 392 (P20.17i).

### PR-52 `compile_matchPids` (P20.17i) is stated for every compiler and HIR (2026-11-30, session 392, status: accepted, A-50, option A)

**What is wrong.** As PR-47 for `compile_size` and PR-48 for `compile_prefixShape`: the statement is true (every match state's pattern is one `startPattern` assigned, below `hirs.size = nfa.patternLen`), but it is printed with only `hcomp : comp.compile hirs = .ok nfa`, for every `comp : Compiler` (reverse or forward, with or without the unanchored prefix) and every `hirs` (no `WF`), and no fact of block A1 that reaches a match state's pattern is stated that generally: `compileStarts_spec` (`hwf`, `hrevc`, `hpre`), `compile_ok_decomp` (`hrev`), `compile_spec` (`hwf`, `hrev`, `hpre`; its second conjunct `patternLen = hirs.size` and its fifth `AcceptsFrom nfa … nfa.startAnchored pid s e ↔ ∃ hp : pid.asUsize < hirs.size, …`), `compileStarts_G` and `c_G` (`hwf`, `hrevc`; the `Compiler.CLeaves` predicates `SizeW` and `PatW` are proved only under them). The PLAN text of P20.17i ("`build_spec`'s third conjunct and `Builder.Accepts`") uses `build_spec`, whose hypotheses (`Closed`, `GotoEnds`, `SparseSorted`, the sizes) come from `compileStarts_spec`. Same question as Q-63 (the same binders, the same consumer).

**Evidence.** `.lake/p20/P20.17i/OptMP.lean`, `OptMP.out` (run with `lake env lean`: only `declaration uses sorry`, for option A's statement). Option A' is proved there in five lines from `Compiler.compile_spec`.

**Options.**
- **A (recommended unless it costs more than A'): add `hwf` and `hrevc` after `hirs`, as `compile_size` has them since A-49 and as PR-48's A.** The statement, typechecked (`OptMP.lean`, `compile_matchPids_A`):
  ```lean
  theorem compile_matchPids (comp : Nfa.Thompson.Compiler) (hirs : Array RegexSyntax.Hir)
      (hwf : ∀ h ∈ hirs.toList, h.WF) (hrevc : comp.config.getReverse = false) (nfa : NFA)
      (hcomp : comp.compile hirs = .ok nfa) :
      ∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e → pid.asUsize < nfa.patternLen
  ```
  P20.18's `DFA.trySearchFwd_spec` has `hwfh` and `hrevc` (A-49), so no other statement changes; nothing in the port. The route without `hpre`: a `Compiler.CLeaves` predicate (like `PatW`) "every `.match pid` state of the builder has `pid.asUsize < startPatterns.size`" (leaves: `addMatch` takes the pid of `patternId`, which `startPattern` sets below the new size; `patch` and the other leaves keep match states), through `compileStarts_G` (so for `hpre = false` as well, which `compileStarts_spec` does not cover), then `compile_ok_decomp` for the builder and `startPatterns.size = hirs.size`; and for `build` that a `.match pid` NFA state comes from a builder `.match pid` state with `nfa.patternLen = b.patternLen` (a lemma over `Builder.build`'s first loop, like `build_good`), so that a path of `AcceptsFrom` ending at one has `pid` below `patternLen`. About one session.
- **A': A and also `hpre : comp.config.getUnanchoredPrefix = true`** after `hrevc`: five lines from `compile_spec` (proved in `OptMP.lean`). P20.18's `DFA.trySearchFwd_spec` has `hwfh` and `hrevc` but not `hpre`, so it (and its callers) gains a binder; a caller that builds the NFA without the prefix gets no `hpid`.
- **B: as printed.** A new invariant over every compiler function for any config and HIR (as PR-47's A: `c`, `cConcat`, `cRepetition`, `cAltIter`, `Utf8Compiler` with the reverse suffix cache, `LiteralTrie.compile`), more than one session, with the reverse loop's risk.

Until Q-67 is answered P20.17i3 (`compile_matchPids`) waits; `FwdNfa.hpid` is a field the loop tasks take as a hypothesis, so none of them waits. Found by session 392 (P20.17i).

### PR-53 `step_nostart` (P20.17i) is false for an always-anchored NFA that is not compiled: `FwdInv.nostart` cannot be kept (2026-11-30, session 392, status: accepted, A-50, option A)

**What fails.** `step_nostart`'s first conjunct for `anch = true` (`dfa.nfa.isAlwaysStartAnchored`, `startAnchored = startUnanchored`): after a recorded match, with `j` no match state, `getCachedState c j` is not a `UStart` state. `step_nostart` takes `FwdNfa dfa` (not `hcomp`), and `FwdNfa` does not say that no state reached after a byte can equal the start state. Counterexample, by the coordinator (`.lake/p20/coord/NoStart.lean` and `.out`, run with `lake env lean`): a hand-built always-anchored NFA whose loop returns to the start state itself (0 `\A` → 1; 1 union(2, 3); 2 `a` → 4; 3 match 0; 4 `b` → 0; both starts 0) meets `FwdNfa`'s checkable fields (`nfaWfB`, `lookSummaryB`, `prefixLooksB`, `byteSummaryB`, `prefixShapeB`, one pattern, `StartsAnchored`: every path from 0 passes `\A` first). On `abab` with the real `nextState`: at k = 1, S = [4] holds `Rep` with the recorded empty match at 0, `j.isMatch = false`, and T = [0] is a `UStart` state (`uStartB` true; `Rep` at 2 holds). A compiled NFA gives every `\A` a fresh state, which is why my search finds nothing (`.lake/p20/P20.17i/Hunt.lean`, `Hunt.out`: 17 always-anchored patterns, every {a,b} haystack to length 6, 642 transitions each, 0 bad; `.lake/p20/P20.17/AdvH1.out`: 13,226 random cases, 4,725 always-anchored, 0 wrong). What the library gives and why it does not close the case: `.lake/p20/P20.17i/finding-nostart.md` (every other case of `step_nostart` is proved: `Work.lean`, kept as evidence).

**What the loop uses `nostart` for.** A start-tagged ID means `mat = none`, so the prefilter's jump to the next candidate drops no live thread (P20.17m's `fwdAfter_spec`, P20.17k's `jump_*`). By grep, no proved theorem reads `FwdInv.nostart` or `FwdMid.nostart` (they are fields only, `Hybrid/Dfa.lean`).

**Options.**
- **A (recommended): as Rust's Core, which builds no prefilter for an always-anchored regex** (`reference/regex-automata-0.4.15/src/meta/strategy.rs` line 85, `let pre = if info.is_always_anchored_start() { None }`; `Leangrep/RegexAutomata/Meta/Strategy.lean` line 436, `strategyNew`): `FwdInv.nostart`, `FwdMid.nostart` and `step_nostart`'s first conjunct take `anch = false →` (as `noprefix` does). The changed definitions and statement, typechecked (`.lake/p20/P20.17i/OptNS.lean`, `OptNS.out`: only `declaration uses sorry`):
  ```lean
  -- FwdInv.nostart
  nostart : input.Valid ∧ input.anchored = .no → anch = false → mat.isSome = true →
    ¬ dfa.UStart (dfa.getCachedState c sid)
  -- FwdMid.nostart
  nostart : input.Valid ∧ input.anchored = .no → sid.isQuit = false → anch = false →
    (sid.isMatch = true ∨ mat.isSome = true) → ¬ dfa.UStart (dfa.getCachedState c sid)
  -- step_nostart's conclusion
  (anch = false → (j.isMatch = true ∨ mat.isSome = true) → ¬ dfa.UStart (dfa.getCachedState c j)) ∧
    (anch = false → (j.isMatch = true ∨ mat.isSome = true) → dfa.nfa.prefixState ∉ (dfa.getCachedState c j).decode.ids)
  ```
  The loop tasks that take the jump get `anch = true → dfa.config.getPrefilter = none` (through `FwdIn`: a field `hapre`), and P20.18's `DFA.trySearchFwd_spec` gains `(hapre : nfa.startAnchored = nfa.startUnanchored → cfg.getPrefilter = none)`, which P20.19 discharges from the Core's construction (it needs that the Core builds no prefilter when every HIR starts with `\A`, and that the NFA is always-anchored exactly then: `compileStarts_spec`'s unanchored-start disjunct or a new lemma; not checked). My proofs of the other cases stand under A.
- **B: P20.18 unchanged:** `FwdNfa` gains a field for an always-anchored NFA, what a compiled NFA guarantees (no state after a byte is a start state after a match), proved from `hcomp` by a new A1-style task. Hard to state: it is a fact about the structure of the compiled start (the first `\A` look state is never re-entered, or re-entered only with a match thread), which no statement of block A1 says, and `FwdNfa` is a structure of facts about `dfa.nfa`, not of `hcomp`.
- **C: P20.18 unchanged:** for `anch = true`, `nostart` becomes "a `UStart` state's threads are all useless" (`ustart_fresh`, `hsa`, k > `input.start`), and the jump gets new lemmas with a recorded match (P20.17k's printed statements change): several sessions.

Until Q-68 is answered P20.17i4 (`step_nostart`) waits; so does everything that needs `nostart` for `anch = true`. Found by session 392 (P20.17i).

### PR-54 `Cache.Ok` does not constrain padding entries or the exact unknown ID: `Cache.Keeps` is not provable across an operation that adds a row (2026-11-30, session 403, status: accepted, A-51, option A)

**What is false.** Five conjuncts of P20.17g2's block, each a form of "`Cache.StartTagged dfa c P → Cache.StartTagged dfa c' P` for every `P`, across an operation that adds a row to the table": the second conjunct of `Lazy.addBuilderState_spec` (`(∀ j, idmap j = j) → Cache.Keeps …`), the `Cache.Keeps` conjunct of `Lazy.cacheNextState_spec`, of `DFA.nextState_spec` and of `DFA.nextEoiState_spec` (each through `addBuilderState` with the identity `idmap`), and the second conjunct of `DFA.startState_spec` when `dfa.config.getSpecializeStartStates = false` (its hypothesis on `P` is then vacuous: `idmap` is the identity). The third conjunct of `addBuilderState_spec` (it assumes `P builder.toState`), `tryClearCache_spec` (the tables are rebuilt), `Cache.new_ok`, `Cache.search_ok` and every `Cache.Pres` conjunct are not affected.

**Why.** `Cache.StartTagged` quantifies over every element of `c.trans.toList` and `c.starts.toList`. `Cache.Ok` constrains two kinds of those elements too little: (1) the *padding* entries of a row, positions `alphabetLen ≤ cls < stride` (`sentinels` and `trans_ok` speak only of `cls < alphabetLen`, `quit_ok` of the classes of quit bytes, `shape` of the sizes): any value passes; (2) an entry that is "unknown" (`trans_ok`'s first disjunct, `starts_ok`'s three) need only carry the unknown bit, not be `dfa.unknownId`. So a `Cache.Ok` cache may hold an entry `j0` with the unknown and start bits and the untagged part `states.size * stride`, the row the next push fills. Then `StartTagged c P` says `P (getCachedState c j0) = P (c.states[states.size]!) = P default` (an index past the array reads `default`); after the push the row holds the new state `s`, `getCachedState c' j0 = s`, and for `P := (· = default)` `StartTagged c P` holds and `StartTagged c' P` fails (`s ≠ default`).

**Evidence.** `.lake/p20/P20.17g2/Eval2.lean`, `Eval2.out` (run with `lake env lean`; the coordinator confirmed it). `DFA.new "abc"` (stride 8, `alphabetLen` 6, `getSpecializeStartStates = false`), `c = Cache.new dfa` with `c.trans[7] := (newUnchecked (3 * stride)).toUnknown.toStart` (the padding of sentinel row 0; there is no row ≥ 3, so every clause of `Cache.Ok` is as before and the `sentinels` clause speaks only of `cls < 6`). `c.states[3]?` is `none`. `dfa.startState {}` runs `ok`, `states.size` goes 3 → 4, `j0` is still in the table, and `c'.states[3]! == default` is false. With `P := (· = default)`: `StartTagged c P` (the only start-tagged entry is `j0`; the starts, the map and the saver have none) holds, `StartTagged c' P` does not; `startState_spec`'s hypothesis on `P` holds because `getSpecializeStartStates = false`.

**Why the port is not at fault.** Every row it adds is `Array.replicate dfa.stride dfa.unknownId` (`pushState`, `Leangrep/RegexAutomata/Hybrid/Dfa.lean` line 486), the start table starts as `Array.replicate startsLen dfa.unknownId` (`initCache`, line 506), and the only writes are `setTransition`s (line 442: the index is `from_.asUsizeUntagged + classes.getByUnit unit`) of the quit byte's class (line 490), of `classes.representatives` (`setAllTransitions`, line 448: every class below `alphabetLen`) and of `cacheNextState`'s unit (line 610: a byte's class or `classes.eoi`, below `alphabetLen`), and `setStartState` (line 453) which writes a start ID. So the cache the port builds has `dfa.unknownId` at every unknown entry and at every padding position, and the unknown ID has no start bit. `Cache.Ok` (a definition of the specification) does not say so. The cache `Eval2.lean` builds is one the port never produces.

**Options.**
- **A (recommended): three changes to `Cache.Ok`**, no printed theorem changes. The structure with them, typechecked as a definition (`.lake/p20/P20.17g2/OptA.lean`, `OptA.out`: exit 0, no message; named `Cache.Ok2` there):
  ```lean
  -- trans_ok, first disjunct (was `(c.trans[i * dfa.stride + cls]!).isUnknown = true`):
  c.trans[i * dfa.stride + cls]! = dfa.unknownId ∨
  -- starts_ok, its first clause and the first disjunct of its two others (were `j.isUnknown = true`, `(c.starts[i]!).isUnknown = true`,
  -- `(c.starts[Start.len + i]!).isUnknown = true`):
  starts_ok : (∀ j ∈ c.starts.toList, j = dfa.unknownId ∨ Cache.IdOk dfa c j) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      c.starts[i]! = dfa.unknownId ∨
        dfa.getCachedState c c.starts[i]! = startState0 dfa.nfa dfa.nfa.startUnanchored st) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      c.starts[Start.len + i]! = dfa.unknownId ∨
        dfa.getCachedState c c.starts[Start.len + i]! = startState0 dfa.nfa dfa.nfa.startAnchored st)
  -- a new last field:
  pad : ∀ i, i < c.states.size → ∀ cls, dfa.classes.alphabetLen ≤ cls → cls < dfa.stride →
    c.trans[i * dfa.stride + cls]! = dfa.unknownId
  ```
  Then every start-tagged element of the table is a known entry of a row ≥ 3 (`trans_ok`'s third disjunct: `Cache.IdOk`, so its row is below `states.size` and `getCachedState` does not change when a row is added) or an entry of a sentinel row (`unknownId`, `deadId`, `quitId`: no start bit), every start-tagged element of the start table is `IdOk`, and `Keeps` is provable. What else changes: `cacheOkB` (`Tests/RegexSpec.lean` line 2685) gets the same clauses (`t.isUnknown` becomes `t == dfa.unknownId` in the `trans_ok` loop and in the three `starts_ok` checks, and one loop for `pad` over `[0:c.states.size]` and the classes `[alen:stride]`; the corpus runs then check them: the port satisfies them), the doc comment of `Cache.Ok` (the bullets of `trans_ok`, `starts_ok`; a bullet for `pad`). `Cache.new_ok`, `tryClearCache_spec` and the other proofs keep `pad` (a new row is `replicate stride unknownId`, and the writes are below `alphabetLen`: `cacheNextState_spec` has `hu`). By grep of `LeangrepProofs` and `Tests`, the proved theorems that read `Cache.Ok` are `nextState_dead` (`Hybrid/Dfa.lean`: it reads `hc.sentinels` only, by projection, not by position; it is unaffected) and `cacheOkB`'s consumers; no proof destructures `trans_ok` or `starts_ok` (they are not used yet), and no anonymous constructor of `Cache.Ok` exists (`pad` is last). No change to any printed theorem, to `FwdInv`/`FwdMid`/`FwdOut` (they hold `Cache.Ok`) or to P20.17h to P20.17o.
- **D: change `Cache.StartTagged` instead**: its table clause only for the entries at `cls < alphabetLen` of the rows that are not unknown-tagged, and its start-table clause only for entries that are not unknown-tagged (`j.isUnknown = false → j.isStart = true → …`). `Cache.Ok` stays; the proofs of the five conjuncts are shorter. But `StartTagged` is read by P20.17h (`FwdOut`), P20.17k (`jump_*`) and P20.17m, P20.17n, P20.17o (the loop at a start-tagged ID: every use would cite the position and the known condition, and the loop's sid is a table entry or a start entry), and `Cache.Ok`'s two unconstrained kinds of entries stay a hole for any later statement that quantifies over the table.
- **Not enough: "only `IdOk` entries"** (`StartTagged` over entries with `Cache.IdOk dfa c j`): the junk `j0` without the unknown bit (start bit only, untagged part `states.size * stride`) is not `IdOk` in `c` (its row is past the table) and is `IdOk` in `c'` (the new row; its match tag is clear and the new state is not a match state), so `StartTagged c P` says nothing of it and `StartTagged c' P` needs `P s`.

**Touches the same definition as PR-50 and PR-51** (the fields `saver_ok`, `rows_ne_dead` and `trans_ok`'s third disjunct, already applied by session 395); this edits other clauses of `trans_ok` and `starts_ok` and adds one field. Until Q-69 is answered the five conjuncts above (P20.17g2c2, P20.17g2d, P20.17g2e and P20.17g2f of the split) wait; `Cache.new_ok`, `Cache.search_ok`, `tryClearCache_spec` and the helpers of the pieces before them do not use the changed clauses. Found by session 403 (P20.17g2).

### PR-55 `cacheNextState` can leave a start-tagged ID for the saved state in the cache: `Cache.Keeps` is false on an error exit and on an ok exit after a clear (2026-11-30, session 411, status: accepted, A-52, option B2; revised the same session)

**What is false.** The `Cache.Keeps` conjunct of `Lazy.cacheNextState_spec` (P20.17g2d), of `DFA.nextState_spec` and `DFA.nextEoiState_spec` (P20.17g2e: each calls `cacheNextState` with `current := sid` for an unknown entry, and `hsid` is only `Cache.IdOk` and a row of at least 3), and through them every statement that keeps `Cache.StartTagged` over a call of `nextState` or `nextEoiState`, `FwdOut` holding `StartTagged` on every exit: `eoiFwd_spec` (P20.17l), `fwdAfter_spec` (P20.17m), `fwdLoop_spec` and `fwd_spec` (P20.17n), `findFwdImp_spec` and `trySearchFwd_inv` (P20.17o). It is false when `current.isStart = true` and `saving = true`, in two ways: (1) an **error exit**: `tryClearCache` throws inside `addBuilderState`, and the cache returned has the saver `.toSave current S`; (2) an **ok exit after a clear**: `tryClearCache` clears, `clearCache` puts the saved state back with `pushState dfa state (if oldId.isStart then id.toStart else id)` (port `Leangrep/RegexAutomata/Hybrid/Dfa.lean` line 536), and `pushState` does `statesToId.insert state id` with that start-tagged ID (line 494); `savedStateId` empties the saver, but the map keeps `S ↦ newId`. `Cache.StartTagged`'s saver conjunct (1) and map conjunct (2) then ask `P S` for the start-tagged `current`, which `StartTagged c P` does not give. The `Pres` conjunct, `Lazy.cacheNextState_tags`, the ok exits without a clear and `DFA.startState_spec` (`cacheStartOne` saves nothing) are not affected; with `saving = false` the call cannot fail and clears nothing (`trans.size < MAX` and the state fits).

**Why.** `StartTagged c P` constrains only the start-tagged IDs in `c.trans`, `c.starts`, `c.statesToId` and `c.stateSaver`, and nothing in `Cache.Ok` or in `hcur` (`Cache.IdOk` and a row of at least 3; `IdOk` does not read the start bit) ties a start-tagged `current` to any of them. So for `P := (fun s => s ≠ S)`, `S` the state of `current`'s row, the cache before satisfies `StartTagged c P` (no start-tagged ID at all) and the cache after does not, in both ways.

**Evidence.** `.lake/p20/P20.17g2d/Counter.lean`, `Counter.out` (error exit) and `Counter2.lean`, `Counter2.out` (ok exit after a clear), run with `lake env lean`. `DFA.new "a+b"`; `c2` is the cache after `cacheStartGroup .no Start.text` and `cacheNextState` on `'a'` (5 states; no start-tagged ID in `trans`, `starts`, `statesToId` or the saver); `cur := sid2.toStart` (`isStart` true, row 4). (1) With `cacheCapacity := 0` and `minimumCacheClearCount := some (some 0)` (`DFA.Wf` reads neither), `cacheNextState d1 cur (.u8 'b')` returns `.error` (`tooManyCacheClears`) and the saver is `.toSave id _` with `id.isStart = true`; `d1.nextState cur 'b'` does the same. (2) With `cacheCapacity := 0` only (no minimum count: the clear is allowed), `cacheNextState` returns `.ok`, `clearCount` goes 0 → 1, the saver is `.none`, and `statesToId.get? S = some id` with `id.isStart = true` (one start-tagged map value; none in `trans` or `starts`). `d1.nextEoiState cur` on the same cache returned ok without adding a state (its state was in the map): the same code path, not reached by that input.

**Why the port is not at fault.** Rust's `cache_next_state` (`reference/regex-automata-0.4.15/src/hybrid/dfa.rs` lines 2119 to 2160) does the same: `save_state(current)` (line 2578: `state_saver = StateSaver::ToSave { id, state }`) when the state might clear, then `self.add_builder_state(builder, |sid| sid)?` (line 2149): on an error the `?` returns with the saver still `ToSave`; on a clear `clear_cache` re-adds the saved state, keeping a start tag (the port's line 536 follows it). Rust never claims anything about the start tags of the cache beyond what the search reads: a start-tagged `current` is always one the search got from a table entry, a start-table entry or the map. The saver and the saved state's map entry hold nothing new then. `Cache.StartTagged` and `Cache.Keeps` quantify over every cache and every `current` that `Cache.IdOk` admits, and that is wider than what the search does.

**Options.**
- **B2 (recommended): make the property the search has, "a start-tagged `current` is one of the cache's held IDs", a hypothesis and give it back in the conclusions.** Typechecked in full (`.lake/p20/P20.17g2d/OptB2.lean`, `OptB2.out`: exit 0, `sorry` warnings and one unused-variable warning only). The definition and the changed statements, as the file prints them:
  ```lean
  /-- An ID the cache holds: an entry of the table or the start table, or a value of the map. -/
  def Cache.Held (dfa : DFA) (c : Cache) (j : LazyStateID) : Prop :=
    j ∈ c.trans.toList ∨ j ∈ c.starts.toList ∨ ∃ s, c.statesToId.get? s = some j
  ```
  `Lazy.cacheNextState_spec`, `DFA.nextState_spec`, `DFA.nextEoiState_spec` get one hypothesis, last (`(hheld : current.isStart = true → Cache.Held dfa c current)`, and `sid` for `current` in the other two), and `Cache.Held dfa c' j` in the `∀ j` conclusion beside `Cache.IdOk`; `DFA.startState_spec` gets `Cache.Held dfa c' j` there too; `FwdInv` and `FwdMid` get one field after `tags`, `held : sid.isStart = true → Cache.Held dfa c sid`. Why it is enough: from `hheld`, `StartTagged c P` gives `P (getCachedState c current)` for every `P` (its table conjunct, its start-table conjunct, or its map conjunct with `map_sound`), which is exactly what the two failures need: the saver conjunct on an error exit, the map conjunct after a clear. The `Keeps` conjunct keeps its printed form (every `P`). `Held c' j` for the answer is cheap: the answer of `nextState` is an entry of the table (known) or `addBuilderState`'s ID, which is bound in the map of the cache it returns (`addBuilderState_spec`'s third clause; `setTransition` leaves the map); `startState`'s is an entry of the start table or the dead ID (a table entry: `sentinels`). The loop discharges `hheld` with `FwdInv.held`, and refills `FwdMid.held` from the answer's `Held`. **What changes:** printed statements: `Lazy.cacheNextState_spec` (P20.17g2d2), `DFA.nextState_spec` and `DFA.nextEoiState_spec` (P20.17g2e), `DFA.startState_spec` (P20.17g2f); definitions: `Cache.Held` is new (P20.17g, `Hybrid/Dfa.lean`), `FwdInv` and `FwdMid` of P20.17h get the field `held` (and P20.17m's, P20.17n's and P20.17o's proofs use it: P20.17m's start branch needs it, where its "How" says `IdOk` and `StartTagged` give `UStart` for a start-tagged `sid`, which `IdOk` alone does not; the statements of P20.17l to P20.17o do not change, they hold `FwdInv`/`FwdMid`/`FwdOut` as definitions). **Proved theorems it affects: none**: by grep, `FwdInv` is read in `Hybrid/Dfa.lean` only by `step_rep` (a hypothesis, of which only `hinv.rep` is used) and in the definition `FwdLoopOk`, `FwdMid` by none, no anonymous constructor of either exists, and `Cache.Held` is new; the already proved `Lazy.addBuilderState_spec` and the others of P20.17g2a to P20.17g2c2 are as they are. Session 411's `Lazy.cacheNextState_tags` does not read any of it.
- **D (rejected): drop the saver's conjunct from `Cache.StartTagged`.** It fixes the error exit (the saver is read only by `saved_state_id` in the same call) but not the ok exit after a clear: the map conjunct stays (it is needed: the written entry `next` can be start-tagged only because the map binds its state with that tag, so `P` of its state comes from the map conjunct), and `Counter2.out` shows the map holding `S ↦ newId` with `newId.isStart = true`. Dropping the map conjunct too loses the entry's `P`. (An earlier version of this entry recommended D; `OptD.lean`, `OptD.out` are kept as the evidence of what it typechecks.)
- **B (the plain hypothesis, rejected): `(hst : current.isStart = true → ∀ P, Cache.StartTagged dfa c P → P (dfa.getCachedState c current))`** (`OptB.lean`, `OptB.out`). It makes the specs true, but the loop's `FwdInv.tags` is `StartTagged c UStart` only, so the loop could discharge `hst` for `P = UStart` and not for every `P`; B2 states the same fact without a `P` (the loop proves membership, not a property).
- **C: `Keeps` only on an `ok` exit:** false too after a clear (case 2), and `FwdOut` must hold on every exit (a give-up included).
- **A: `current.isStart = false`:** the loop calls `nextState` at a start-tagged `sid` (Rust's `find_fwd_imp`: the tagged `sid` is the next `current`).

**Until Q-70 is answered** `Lazy.cacheNextState_spec` (P20.17g2d2), `DFA.nextState_spec` and `DFA.nextEoiState_spec` (P20.17g2e) and `DFA.startState_spec` (P20.17g2f, if B2) wait; `Lazy.cacheNextState_tags` (P20.17g2d1) does not. The later tasks that read these wait through them. Found by session 411 (P20.17g2d); the ok exit after a clear was found by the coordinator.

### PR-56 `final_flag` (P20.17l) is false without `PrefixShape`, and `eoiFwd_spec` for the dead ID (2026-11-30, session 421, status: accepted, A-53)

**What is false.** `final_flag` as PLAN.md P20.17l first printed it (hypotheses `hwf hsz hsum hrev hkind hu hrep`, no `hpre`): its first
conjunct `(succState nfa kind S u).isMatch = (th.find? fun t => nfa.isMatchState t.1).isSome`.

**Why.** `Rep.ids` says `th.map (·.1)` is `recomp nfa S u` with the prefix states and the capture states filtered out, while `succState`
reads the first match state of `recomp` itself (`succ_match`). The two agree only if a match state is never filtered out, that is, never a
prefix state (`matchState_F`, which takes `nfa.PrefixShape`). `NFA.WF` says only that successors and starts are in range and the sparse
tables are sorted, so an NFA with `startAnchored ≠ startUnanchored` whose `startUnanchored` is a match state meets every hypothesis.

**Evidence.** `.lake/p20/P20.17l/FinalFlag.lean` and `FinalFlag.out` (run with `lake env lean`; `Tests.RegexSpec`'s `handNfa`,
`nfaWfB`, `lookSummaryB`, `prefixShapeB`, `repB`, `thOf`): `handNfa [.fail, .match 0] 0 1` (`startAnchored` 0, a fail state;
`startUnanchored` 1, a match state), the empty haystack, `k = 0`, `S` the state with the one NFA state 1, `anch = false`, `mat = none`,
`rs = none`: `nfaWfB = true`, `lookSummaryB = true`, `prefixShapeB = false`, `stOkB = true`, `recomp = [1]`, `repB = ""` (every field of
`Rep` holds: `th = []`, no path from the fail state reaches a match, `alive` holds because `prefixState` is state 1, which is in `S`),
`thOf = []`, so the statement's right side is `false`, while `succState`'s `isMatch` is `true`.

**Why the port is not at fault.** A compiled NFA with an unanchored prefix has `startUnanchored` the union of the anchored start and the
prefix's loop state (`compile_prefixShape`, P20.17d), never a match state, and the lazy DFA's NFA is compiled (`FwdNfa.hpre`). The
hand-built NFA is not one the compiler makes. Nothing in the port changes.

**The fix (accepted, A-53).** `final_flag` takes `(hpre : nfa.PrefixShape)` after `hsz`. Its one user, `eoiFwd_spec`, has it from
`hN : FwdNfa dfa` (`hN.hpre`); no other statement changes.

**Second point: `eoiFwd_spec` is false for the dead ID.** As PLAN.md P20.17l first printed it (no hypothesis on `sid` beyond `FwdInv`): its
third conjunct, `FwdPost` of the answer. `FwdInv.id` allows `sid = dfa.deadId`, and `FwdInv.rep` needs a byte after the span that is no
quit byte; the dead row loops to the dead ID on every byte (`Cache.Ok.sentinels`), so a quit byte there is no error from the dead ID, and
`eoiFwd` returns `ok (deadId, mat)` with `mat` unconstrained (`nostart` and `noprefix` need `mat.isSome`). **Evidence.**
`.lake/p20/P20.17l/EoiDead.lean`, `EoiDead.out`: the pattern `a|\bz` with `unicodeWordBoundary` (the quit set holds 0xC3), the
haystack `a` and 0xC3, the span `[0, 1)`: `input.end = 1 < 2`, the byte at 1 is a quit byte; `eoiFwd dfa input dfa.deadId none` is
`ok (dead, none)` while the NFA matches `a` at `[0, 1)`, so `FwdPost none` is false; from the start state the same call is an error
(quit), as it should be. (The cache in the evaluation has no search in progress; `FwdInv.prog` is about the cache and does not change
the point.) **Why the port is not at fault.** `fwdLoop` never calls `eoiFwd` with the dead ID: the dead state is tagged, a tagged state
ends the scan and `fwdAfter` returns at the dead state (Rust's `find_fwd_imp` does the same); `scanFwd_spec` (`stopped = false`) leaves an
untagged ID. **The fix (accepted, A-53).** `eoiFwd_spec` takes `(hnd : sid.isTagged = false)` after `hinv` (the user chose it over
`sid ≠ dfa.deadId`; it gives `sid ≠ dfa.deadId` since the dead ID is tagged); P20.17n and P20.17o call it with an untagged ID and handle a
tagged one at the span's end separately (their PLAN.md lines say so).

### PR-57 `fwdAfter_spec`, `fwdLoop_spec` and `fwd_spec` (P20.17m, P20.17n) are false for an anchored input (2026-11-30, session 423, status: accepted, A-55, option A)

**What is false.** The first conjunct (`FwdOut`) of `fwdAfter_spec` as PLAN.md P20.17m printed it, and the first conjunct of
`FwdLoopOk` as `fwdLoop_spec` and `fwd_spec` (P20.17n) conclude it, for an input with `input.anchored ≠ .no`. None of the three
had a hypothesis on `input.anchored`; `FwdMid` and `FwdInv` read it only in the guards of `rep`, `nostart` and `noprefix`, which are
vacuous for an anchored input.

**Why.** For a start-tagged `sid`, `pre = some p`, a candidate with `span.start > k` and `univ = false`, `fwdAfter` runs
`prefilterRestart dfa input span.start`, that is `startStateForward (input.setStart span.start)`, whose configuration has the input's
`anchored`. `DFA.startState_spec` keeps `Cache.StartTagged P` only when `P` holds of `startState0 … (dfa.startIdOf config.anchored) st`
for every `st` (or start states are not specialised); for `.yes` that is the anchored start, which is no `UStart` state when the NFA has
an unanchored prefix (`ustart_prefix`). With specialised start states the restart writes a start-tagged ID of the anchored start state
into the start table, so `Cache.StartTagged … UStart`, and with it `FwdOut`, fails.

**Evidence.** `.lake/p20/coord/AnchRestart.lean` and `AnchRestart.out` (run with `lake env lean`; `Tests.RegexSpec`'s `cacheOkB`,
`startTaggedB`, `uStartB`, `outB`, `idOkB`). The pattern `(?m:^)a` (`lookSetPrefixAny` not empty, so `univ = false`), a byte-set
prefilter on `\n`, `specializeStartStates`; the cache is the one an unanchored search leaves after `startStateForward` (its start-tagged
ID is an unanchored start state) and `searchStart k`.
- `fwdAfter_spec`: haystack `x\na` with `anchored := .yes`, `k = 0`, `sid` that start-tagged ID, `mat = none`. The fields of `FwdMid`
  that do not read the input hold (`Cache.Ok`, `StartTagged … UStart`, `held`, a search in progress, `IdOk`, row 3) and `outB` is true
  before; `fwdAfter` jumps to the `\n` at 1 and restarts, and the cache after has a start-tagged ID whose state is the anchored start
  (NFA states `[2]`): `outB` is false. `IH` holds for this input: from a position `k' ≥ 1` the prefilter's candidate is never past `k'`
  (the `\n` at 1 is found from 1, none from 2), so no restart follows, and every other operation keeps `StartTagged`
  (`Cache.search_ok`, `DFA.nextState_spec`, `DFA.nextEoiState_spec`).
- `fwd_spec` and `fwdLoop_spec`: haystack `xx\na` with `anchored := .yes`, `k = 1`, `sid` the start-tagged unanchored start state for
  the look-behind `x` (cached by an unanchored search that started at 1). `FwdInv` at 1 holds (the same fields; `rep`, `nostart` and
  `noprefix` are vacuous); the transition on the `x` at 1 returns the same start-tagged ID, `fwdAfter` jumps to the `\n` at 2 and
  restarts, and `outB` is false after `fwdLoop`. So `FwdLoopOk` at 1 is false (`fwd_spec`), while `IH` holds from 2 on (the candidate
  from 2 is 2 itself, none from 3: `fwdLoop_spec`).
- With an unanchored input every one of these runs keeps `outB`.

**Why the port is not at fault.** Rust's `find_fwd` (`hybrid/search.rs`) runs no prefilter for an anchored input, as the port's
`Search.findFwd` does; `fwdAfter` and `fwdLoop` take `pre` as a parameter, and the lemmas quantify over every one. A-47 (PR-37 option A)
already limited `Inv` to unanchored searches: `findFwdImp_spec`, `trySearchFwd_inv` (P20.17o) and `DFA.trySearchFwd_spec` (P20.18) take
`input.anchored = .no`. Only the three loop lemmas lacked it.

**Options.**
- **A (accepted, A-55): `(hno : input.anchored = .no)` after `hanch`** in `fwdAfter_spec`, `fwdLoop_spec` and `fwd_spec`. `FwdLoopOk`,
  `FwdInv`, `FwdMid` and the port do not change; `fwdLoop_spec`'s `IH` and `fwd_spec`'s induction are about the same input;
  `findFwdImp_spec` passes its `hno`.
- B: `(hpa : input.anchored = .no ∨ pre = none)`. More general (an anchored search with no prefilter, as `findFwd` runs it); no caller
  needs it.
- C: the cache conjunct guarded by `input.anchored = .no →`. It changes the conclusions.

**Note for the loop tasks (no statement change).** With `hno`, `FwdOut` still has to hold without `FwdIn` (a prefilter that does not meet
`PrefilterSkips`, an invalid input, a candidate past `input.end`), where `FwdInv` at the candidate cannot be built and `IH` does not apply
(session 396's note). A cache-only induction over `fwdLoop` and `fwdAfter` (helper lemmas) gives it; P20.17n and P20.17o reuse it.

Found by the coordinator of the Phase 20 run before dispatching P20.17m (session 423).

### PR-58 The loop contract admits the dead ID at a quit byte, and `FwdMid` has no evidence at the exits that stop before reading the next byte (2026-11-30, session 424, status: accepted, A-56, option A)

**What is false.** (1) `FwdLoopOk dfa input anch pre earliest univ k` for every `k ≤ input.end` with `k < input.haystack.size` and a quit byte at `k`, when the input has a match: so `fwdLoop_spec` (its `IH` is vacuous at `k = input.end`) and `fwd_spec` as PLAN.md P20.17n prints them. This is the user's review finding (PLAN.md "Phase 20 review findings (2026-11-30)", the P20.17m–n item), which says the example is at the end of the span; the same holds at every `k` before it. (2) The review's second target, `fwdAfter_spec` (P20.17m), is **not refuted** by the same facts, and its planned proof cannot be carried out at reachable states: see "`FwdMid`" below.

**Why.** `FwdInv.rep` asks for `Rep` only when the byte at `k` is no quit byte (`Rep.look` is false at a Unicode word look on a non-ASCII byte), and `FwdInv.nostart` and `noprefix` need `mat.isSome`; `FwdInv.id` allows `sid = dfa.deadId`. So `FwdInv dfa input anch c deadId k none` holds at a quit byte for every cache with `Cache.Ok`, `StartTagged`, a search in progress. The real `fwdLoop` from the dead ID returns `ok mat` whatever `mat` is: the dead ID is tagged, `step` is `nextState_dead` (the dead row loops on every byte, quit bytes included, `Cache.Ok.sentinels`), `fwdAfter` stops at the dead tag; at `k = input.end`, `fwdFinish` runs `eoiFwd`, whose step on the quit byte is again dead and no error (PR-56's second point, A-53, fixed only `eoiFwd_spec`). With a match in the input `FwdPost none` is false.

**`FwdMid`.** `FwdMid.rep` is guarded by "no quit byte at `k + 1`" in the same way, and `fwdAfter` makes three exits before it reads that byte: the dead ID (returns `mat`), a match ID under `earliest` (returns the match ending at `k`), and a start-tagged ID whose prefilter finds no candidate from `k` (returns `mat`); a fourth path, the jump to a candidate past `k + 1`, goes on to `fwdLoop` at the candidate and needs `Rep` there. P20.17m's "How" gets each from `Rep` at `k + 1` (`rep_post_dead`, `rep_post_some`, `jump_none`, `jump_rep`). With a quit byte at `k + 1` there is none.
- `FwdMid` admits states whose exit answer is wrong: `MidDead.out` (`a|\bz`, `61 78 79 C3`, span `[0,3)`, `k = 2`, `sid = deadId`, `mat = none`: `fwdAfter` returns `none`, a match ends at 1), `Contract.out` `junk-start` (a held start-tagged `UStart` ID, `mat = none`, a prefilter that finds nothing from 2: `none`) and `junk-match` (a match-tagged row of the cache, `earliest`, an input with no match: `some 1`; its `IH` witness is `fwdLoop 2 dead (some 1) => some 1` on that input, `FwdInv` for the dead state with a record checked by `uStartB` and the prefix test).
- But `fwdAfter_spec`'s `IH` is contradictory at each of them: `IH (k + 1)` quantifies over every record, and `FwdInv … deadId (k + 1) m` holds at the quit byte for `m = none` and for `m = some x` (same cache; `nostart` and `noprefix` hold of the dead state), and `fwdLoop (k + 1) deadId m` returns `m`, so `IH` says `FwdPost none` and `FwdPost (some x)` (`Contract.out`, first block: `ok none` and `ok (some 2)`). So `fwdAfter_spec` is true at these states by a false hypothesis, and **`MidDead.out` does not refute it**.
- Two consequences. (a) A repair of `FwdInv` alone would, I expect, make `IH` satisfiable at these states (not run: it is the theorem to prove) and then `fwdAfter_spec` is false there: the repair must cover `FwdMid`. (b) The states are not only junk: the same three exits are **reachable** with a quit byte at `k + 1` and the right answer (`Contract.out`: `a|\bz` on `61 78 79 C3`: the dead exit at `k = 2`, `mat = some 1`, answer `some 1`; `a|\bz` on `61 78 C3`, span `[0,2)`, `earliest`: the match exit at `k = 1`, answer `some 1`; `\bzz` on `78 7A 79 C3` with the byte-set prefilter `z` and `specializeStartStates`: the start-tagged exit at `k = 2`, the prefilter finds none from 2, answer `none`, and `trySearchFwd` is `ok none`, no quit error). There `FwdMid.rep` is vacuous and nothing else says why the answer is right. (c) **The jump** is reachable over a quit byte too, in the loop and at the entry, and `jump_rep` takes `Rep` at `k + 1` (resp. at `input.start`, from `startBuilder_rep`, whose `hq` needs the byte at `input.start` to be no quit byte): `Contract.out` `jump-loop` (`\bzz`, the byte-set prefilter `z`, `x z y C3 sp z z`: at `k = 2` the state is start-tagged, the byte at 3 is a quit byte, the prefilter finds 5, the restart at 5 is fine, the answer is `some 7`), `jump-entry` (`C3 sp z z`: the quit byte is at `input.start`, the first candidate is 2, `some 4`) and `jump-univ` (`zz\b`, `sp C3 A9 z z`, `lookSetPrefixAny` empty so no restart: `jump_rep`'s `hq` also asks the byte before the candidate, 0xA9, to be ASCII, and nothing checks it; yet `repB` at the candidate is true, the start state has no `lookNeed`: `jump_rep` is over-hypothesised there; answer `some 5`).

**Evidence** (all run with `lake env lean`; `.lake/p20/P20.17m/`): `ReviewDead.lean`, `ReviewDead.out`, `ReviewDead.rerun.out` (the review's example, copied from `.lake/p20/coord/` and rerun: `(true, true, true, Except.ok none, true, 1, "error")`); `MidDead.lean`, `MidDead.out`; `Contract.lean`, `Contract.out` (the `IH` check with the decidable fields `cacheOkB`, `startTaggedB`, `idOkB` printed; the reachable walks with the real `nextState` and the real `fwdAfter` at each position: the three exits and the three jumps; the two junk states; `fwdLoop` from the dead ID at `k < input.end`); `Contract2.lean`, `Contract2.out` (`eoiFwd` from the dead ID at the end of the haystack: `(dead, none)`, the cache unchanged, `nextEoiState dead = dead`); `Fields.lean`, `Fields.out` (option A's fields in decidable form keep the reachable states and exclude the unreachable ones); `blocks/extract.py`, `blocks/*.lean`, `blocks/helpers.lean`, `mk.py`, `runtc.sh` (how `DfaA.lean` and `DfaB.lean` were made: the statements are cut out of PLAN.md by script, the lemma statements are `blocks/helpers.lean`); `Dfa0.out`, `DfaA.out`, `DfaA.exit`, `DfaB.out`, `DfaB.exit` (the typechecks, below).

**Why the port is not at fault.** Rust's `find_fwd_imp` has the same exits and the answers above are right (`trySearchFwd` is `some 1`, `some 1`, `none`; `AdvH1`'s 13,226 random cases are right). A quit byte is an error only when a transition reads it, and the three exits and the dead row do not. The contract quantifies over every ID `Cache.IdOk` admits, which is wider than what the search reaches (as PR-55 and PR-56).

**Why `regex-spec` passes.** Its `fwd_spec` and `fwdLoop_spec` checks run `fwdLoop` only from the states of `loopTrace`'s walk, which follows the real transitions from `startStateForward`: it never stands in the dead ID at a quit byte unless the search got there, and then `mat` is the right record. A check from states that are not on the walk would have caught it: at every position with a quit byte (and at `input.end` when the byte after the span is one), call `fwdLoop` from `dfa.deadId` with `mat = none` and with `mat = some (HalfMatch.new pid 0)` on the walk's cache, count the case only if the decidable `FwdInv` holds, and then require `outB` and `postB` of the answer. With today's `invOk` both cases count and one fails whenever the input has a match (and `FwdPost none` and `FwdPost (some x)` cannot both hold: the same check shows `IH` false); with option A's `invOk` (below) a state counts only if its record is already the right answer, and then the answer is that record.

**Options.** Each has to give, for the eight cells below, a field that yields the answer or the `Rep` when the byte after is a quit byte (or, at the entry, the byte at `input.start`), and a lemma that establishes the field from `FwdInv` at `k` and the transition without `step_rep`'s `hq1`. (`.lake/p20/P20.17m/DfaA.lean` and `DfaB.lean` hold the statements of these lemmas with `sorry`.)

| cell | field (A) | lemma that establishes it |
|---|---|---|
| dead exit of `fwdAfter` | `FwdMid.exits`, 1st conjunct | `step_dead_post` |
| `earliest` match exit | `FwdMid.exits`, 2nd | `step_match_some` |
| start-tagged exit, prefilter finds none | `FwdMid.exits`, 3rd | `step_start_none` |
| jump to a candidate past a quit byte at `k + 1` | `FwdMid.exits`, 4th | `step_start_jump` |
| the same at the entry (quit byte at `input.start`) | none: `findFwdImp_spec`'s own step | `entry_jump_rep` |
| the jump with `lookSetPrefixAny` empty (no restart, so nobody checks the byte before the candidate) | `jump_rep`'s `hq` | `jump_rep_univ` |
| entry in the dead ID (always-anchored NFA, empty start closure, quit byte at `input.start`) | `FwdInv.dead` | `start_dead_post` |
| `fwdFinish` at the dead ID / at a start-tagged ID | `FwdInv.dead` / `FwdInv.held`, `id` | `eoiFwd_dead` / `eoiFwd_spec_tagged` |

- **A (recommended): `FwdInv` gets a field `dead`, `FwdMid` a field `exits` and `rep` excludes the dead ID.** Typechecked in the whole proof module (`DfaA.lean`, `DfaA.out`, `DfaA.exit`: `Hybrid/Dfa.lean` with the three edits below, the statements of P20.17m to P20.17o and P20.18 and the nine lemma statements appended with `sorry`: **exit 0**, 178 warnings, 162 of them the module's own (`Dfa0.out` is the unchanged module: exit 0, 162) and 16 `declaration uses 'sorry'` (9 lemmas, 7 statements); every axiom guard of the module still passes; the header of P20.17m to P20.17o is the printed one, and P20.18's statement needs `Compiler` added to its `open … (NFA PrefilterSkips)` line, which its own module will do). The text:
  ```lean
  -- FwdInv, after `noprefix`:
    /-- The dead ID ends the search with `mat` (its row loops on every byte, a quit byte included, so `rep`'s quit guard does not
    stop the search there): `mat` is already the answer (PR-58, Q-71). -/
    dead : input.Valid ∧ input.anchored = .no → sid = dfa.deadId → FwdPost dfa.nfa input mat
  -- FwdMid: `rep`'s first line becomes
    rep : input.Valid ∧ input.anchored = .no → sid.isQuit = false → sid ≠ dfa.deadId →
  -- (the rest of `rep` as printed), and after `noprefix`:
    /-- What `fwdAfter` answers before it reads the byte at `k + 1` (PR-58, Q-71): `rep` says nothing when that byte is a quit
    byte, and the dead ID, a match ID under `earliest` and a start-tagged ID whose prefilter finds no candidate all end the search
    without reading it, and the jump to a prefilter candidate past the byte needs `Rep` there. Each is the claim of that exit, from
    `FwdInv` at `k` and the transition (`step_dead_post`, `step_match_some`, `step_start_none`, `step_start_jump`), or, when the byte
    is no quit byte, from `rep` (`rep_post_dead`, `rep_post_some`, `jump_none`, `jump_rep_univ`). -/
    exits : input.Valid ∧ input.anchored = .no → sid.isQuit = false →
      (sid = dfa.deadId → FwdPost dfa.nfa input mat) ∧
      (sid.isMatch = true → ∃ pid s e, dfa.nfa.InputMatch input pid s e) ∧
      (anch = false → sid.isStart = true → mat = none → ∀ p : Util.Prefilter,
        PrefilterSkips p input (dfa.nfa.Starts input) → p.find input.haystack ⟨k, input.end⟩ = none →
          FwdPost dfa.nfa input none) ∧
      (anch = false → sid.isStart = true → mat = none → ∀ (p : Util.Prefilter) (span : Span) (S2 : State),
        PrefilterSkips p input (dfa.nfa.Starts input) → p.find input.haystack ⟨k, input.end⟩ = some span →
          k < span.start → span.start ≤ input.end →
          ((dfa.nfa.lookSetPrefixAny.isEmpty = true ∧ S2 = dfa.getCachedState c sid) ∨
            S2 = startState0 dfa.nfa dfa.nfa.startUnanchored
              (startOfLB dfa.nfa (Util.Start.Config.fromInputForward (input.setStart span.start)).lookBehind)) →
          (dfa.nfa.lookSetAny.containsWordUnicode = true →
            (span.start < input.haystack.size → input.haystack[span.start]! < 0x80) ∧
            (dfa.nfa.lookSetPrefixAny.isEmpty = false → input.haystackStart < span.start →
              input.haystack[span.start - 1]! < 0x80)) →
          ∃ th rs, Rep dfa.nfa input anch span.start S2 none th rs)
  ```
  (`FwdMid.rep` must exclude the dead ID: from a dead `sid` at a quit byte `k` the transition gives the dead ID again, and `Rep` at `k + 1` for it, when the byte at `k + 1` is no quit byte, is not available. Its answer is `exits`'s. The third conjunct has `anch = false →` because an always-anchored NFA has no prefilter, `FwdIn.hapre`; `jump_none`'s `input.start ≤ k` is the note at the end.) `FwdPost` is the field's content because it does not mention `k`: the dead exit's claim passes from `FwdInv` to `FwdMid` and to `FwdLoopOk` unchanged.
  - *Initial entry* (`findFwdImp`): `initFwd`'s start state is `startState0 … startUnanchored (startOfLB …)` (`startState_spec`). Not the dead ID: `dead` is vacuous. The dead ID (only for `anch = true`: an unanchored start state holds the prefix state, `ustart_prefix`): `start_dead_post` (no match at all, a quit byte at `input.start` included: `startBuilder_rep` needs `hq` for the look, which a dead state does not have: `lookNeed` is empty). The prefilter's first candidate: the restart state is a `UStart` state (`anch = false` under `FwdIn.hapre`), so not dead, and a jump to `input.end` is a `FwdInv` at `input.end` with a non-dead `sid`; its `rep` at the candidate (when the byte there is no quit byte) is `jump_rep_univ` with `Rep` at `input.start` from `startBuilder_rep` when the byte at `input.start` is no quit byte, and `entry_jump_rep` when it is (`jump-entry`: the first candidate over a quit byte; the printed P20.17o text sends this case to `startBuilder_rep` and `jump_rep`, which need `hq` at `input.start`).
  - *Every recursive call.* `fwdAfter` → `fwdLoop (k + 1) sid mat` for the untagged, start and match branches: `sid` is not the dead ID (the dead tag is its own branch), `dead` vacuous, the other fields as before (`rep` from `FwdMid.rep`, whose new guard `sid ≠ dfa.deadId` holds). The jump, with and without the restart state, `span.start = input.end` included: `sid` is the start-tagged one or the restart state, non-dead; `rep` at the candidate (a byte there that is no quit byte, `hq`'s first conjunct) is `FwdMid.exits`'s fourth conjunct (`step_start_jump`; the restart case's `hq` second conjunct is `startState`'s refusal of a quit byte before the new start, the no-restart case drops it: `jump_rep_univ`). The table walk's exits: `scanFwd_aux` builds `FwdInv` for an untagged `sid` and gets `dead` for free (compiled: three lines in `DfaA.lean`). `fwdFinish`: `eoiFwd_spec` for an untagged `sid`; for a start-tagged non-dead `sid` at `input.end` (a jump to the end, A-53's gap) `eoiFwd_spec_tagged`, whose proof is `eoiFwd_spec`'s with `h3` from `hinv.id.2` (the non-dead disjunct) and `hheld` from `hinv.held` (`eoiFwd_spec` used `hnd` for these two only); for the dead ID `eoiFwd_dead` and `FwdInv.dead`.
  - *The review's example* is excluded: `FwdInv … deadId 1 none` needs `FwdPost none`, and `a` matches `[0,1)` (`Fields.out`: false), as for `some x`. *Valid tagged start states at the end* stay covered (`eoiFwd_spec_tagged`).
  - **What changes.** Definitions: `FwdInv` (one field), `FwdMid` (one guard, one field), P20.17h's text. Proved theorems that read or build them: `step_rep`, `step_nostart`, `step_nostart_nq`, `scanFwd_spec`, `eoiFwd_spec` take `FwdInv` as a hypothesis and use `rep`, `id`, `held` only: they compile unchanged (`DfaA.lean`); `scanFwd_aux` builds one: +3 lines (`dead := fun _ h => by …`); no proved theorem reads `FwdMid`. Printed statements of P20.17m to P20.17o and P20.18: **their text does not change** (they say `FwdInv`, `FwdMid`, `FwdLoopOk`); their meaning does (`DfaA.lean`: all of them typecheck). P20.17m's "How": its dead, match and start branches take the answer from `FwdMid.exits`; `rep_post_dead`, `rep_post_some`, `jump_none` and `jump_rep_univ` are used inside `step_dead_post`, `step_match_some`, `step_start_none` and `step_start_jump` for a byte at `k + 1` that is no quit byte, and the new lemmas are proved from `Rep` at `k` and `next`'s facts (as `step_nostart_nq`, session 420: `next_rep` uses the byte at `k + 1` only in `look_step` and in `next_th_same` and `next_th_grow`; `next_covers`, `next_record` and `next_prefix` do not). Where the lemmas live: `step_dead_post`, `step_match_some`, `step_start_none`, `step_start_jump`, `eoiFwd_dead`, `eoiFwd_spec_tagged` build `FwdMid.exits` and the `fwdFinish` cases in P20.17n; `start_dead_post` and `entry_jump_rep` are P20.17o's; `jump_rep_univ` is a copy of `jump_rep` (P20.17k2b2) with a weaker `hq`, in the module of whoever needs it first. Their cost, by what they need: `jump_rep_univ` is small (`jump_rep`'s proof, where the second conjunct is used only through the restart state's look-behind: check by reading its proof); `step_start_jump` and `entry_jump_rep` are `step_start_none`'s argument with `jump_rep_univ`'s conclusion;  `step_match_some` is small (`final_flag` and a match thread's `InputMatch`); `eoiFwd_dead` and `eoiFwd_spec_tagged` are small (a copy of `eoiFwd_spec`); `step_dead_post` and `start_dead_post` need `Rep` or `StepOf` for the dead state without the look at `k + 1` (`LookOk` of the dead state is empty): one session each, perhaps; `step_start_none` is the largest of the four (the byte moves' targets are in the start closure, which uses only look-behind facts: a thread that started before `k` and is alive at `k + 1` is a thread a fresh start at `k + 1` has, so a match it makes is a match from `k + 1`, which `PrefilterSkips` excludes). P20.17n probably splits (Phase 13 rule 7).
  - **Tests/RegexSpec.lean** (not edited in this step): `loopTrace`'s `invOk` gets `(sid != dfa.deadId || postB input ms mat)` (not `quitHere`-guarded); `midOk` gets the conjuncts of `exits` (`j != dfa.deadId || postB input ms mat`; `!j.isMatch || !ms.isEmpty`; and, with a prefilter that meets `PrefilterSkips`, `anch || !j.isStart || mat.isSome || find from k isSome || postB input ms none`; and `repB` at the candidate for the jump, where `jumpChecks` already calls it, now also at a quit byte at `k + 1` and at the entry with a quit byte at `input.start`) and skips `repE'` for the dead ID; the regression check above (`fwdLoop` from the dead ID at every position with a quit byte, both records) as `fwdLoop_spec/dead`, with the review's example (`a|\bz`, `61 C3`, span `[0,1)`) as a case of its own that must make `invOk` false for `(deadId, none)`, and the three jumps of `Contract.out` (`\bzz` on `x z y C3 sp z z`, `\bzz` on `C3 sp z z`, `zz\b` on `sp C3 A9 z z`, byte-set prefilter `z`) as adversarial inputs. The floors stay; the new checks get floors in their tasks.
- **B: `FwdInv.id` loses the dead ID, `FwdMid` as in A.** `FwdInv.id : Cache.IdOk dfa c sid ∧ 3 ≤ sid.asUsizeUntagged / dfa.stride`; the dead start state is `findFwdImp_spec`'s own case (`fwdLoop` from the dead ID by hand: `searchUpdate`, `nextState_dead`, `searchFinish`, or `eoiFwd_dead`; `start_dead_post` for `FwdPost none`; the restart to a dead state only without `FwdIn`: the cache-only lemma). Typechecked as A (`DfaB.lean`, `DfaB.out`, `DfaB.exit`: exit 0, 178 warnings, 16 `sorry`), with **two proved theorems edited**: `eoiFwd_spec` (`h3 := hinv.id.2`) and `scanFwd_aux` (`h3 := hid.2`, `exact hge`); the rest compile unchanged. It needs the same nine lemmas, and `FwdLoopOk` says nothing of a dead state, so the entry computes the loop's behaviour itself. Fewer fields, more edits to proved code and a bigger entry proof: not preferred. `FwdMid` is the same in A and B: B alone does not repair it.
- **C: restrict the contract to reachable loop entries** (the review's second suggestion). Not typechecked: it is an inductive predicate over the loop's own steps (`FwdReach c sid k mat`, built from the entry and from `fwdAfter`'s branches), and `FwdLoopOk` would quantify over it. It removes none of the nine lemmas (the exits and the jumps at a quit byte need the same facts from `Rep` at `k`), adds a second preservation proof (that of `FwdReach`, over every branch, jump and table-walk exit) beside the `FwdInv` one the loop still needs for `Rep`, and `loopTrace` would need a decidable `FwdReach`. Not preferred.
- **D: the dead ID has `Rep` whatever the byte** (`rep`'s guard `sid = dfa.deadId ∨ …`), keeping `rep_post_dead`'s text. Not typechecked. It covers one cell of five (the match and start exits remain) and needs `Rep` for the dead state at `k + 1` from `Rep` at `k` (no `hq1`), from the dead state at `k` (the dead→dead step) and at the entry; a `FwdPost`-valued field (A) needs none of the dead→dead steps. Not preferred.

**Note (found while reading `jump_none`; settled by A, a latent gap otherwise).** `jump_none` takes `hp0 : input.start ≤ p0`, with `p0 = k` (the prefilter is called from `k`). The printed `FwdMid` gives `Rep` at `k + 1`, whose `pos_range` is `input.start ≤ k + 1`, so at `k + 1 = input.start` the start-tagged exit has no `input.start ≤ k` (no real loop is there: a transition at `k < input.start` is never made). Under A `step_start_none` takes `input.start ≤ k` from `FwdInv` at `k` (`Rep.pos_range`), and `FwdMid.exits` carries the claim.

**Until Q-71 is answered** P20.17m, P20.17n and P20.17o wait (their `IH` and their entry proof read the definitions), and with them P20.18. The cache-only lemma of PR-57's note (`FwdOut` from `Cache.Ok` and `StartTagged` alone, for every unanchored input, whatever `FwdInv` says) does not read `FwdInv` or `FwdMid` and can be proved meanwhile. Found by the user's review; `FwdMid`, the reachable exits and the `IH` argument by session 424.

### PR-59 `step_start_none` and `step_start_jump` (P20.17n3, P20.17n4) are false for a forged start tag (2026-11-30, session 431, status: accepted, A-57)

**What is false.** `step_start_none` and `step_start_jump` as PLAN.md P20.17n3 and P20.17n4 first printed them: their hypotheses on `j` are
`hnext : NextRes dfa c (dfa.getCachedState c sid) input.haystack[k]! j` and `hj : j.isStart = true`, and the conclusion (`FwdPost none`, and
`Rep` at the candidate) needs the state of `j` to be an unanchored start state.

**Why.** `NextRes` gives `Cache.IdOk dfa c j`, the quit and unknown flags and `getCachedState c j = succState … S (.u8 b')`. `Cache.IdOk` does
not read the start bit, and `LazyStateID.toStart` keeps `asUsizeUntagged`, `isUnknown`, `isDead` and `isQuit` (and the match bit), so
`j0.toStart` of a real ID `j0` of a non-start state meets `NextRes` and `hj`. `UStart (getCachedState c j)` would come from
`Cache.StartTagged … UStart` only for an ID the cache holds (`Cache.Held`), which `NextRes` does not give.

**Evidence.** `.lake/p20/P20.17n3/finding.txt` (the worker's argument) and the coordinator's `.lake/p20/coord/ForgedStart.lean` and
`ForgedStart.out`: the pattern `ab` on `ab`, a byte-set prefilter `{a}` (it meets `PrefilterSkips`), specialised start states, `k = 1`,
`anch = false`, `mat = none`, `sid` the state after `a`, `j` the real transition on `b` with the start bit set: `invOkB` (`FwdInv` at 1) true,
`nextResB` true, no quit byte, `skipsOkB` true, the prefilter finds nothing from 1, `postB none` false (`ab` matches `[0, 2)`), and `uStartB`
of the state of `j` false.

**Why the port is not at fault.** `nextState` returns an ID the cache holds (`Cache.Held`), and with `Cache.StartTagged … UStart` a start-tagged
held ID names a `UStart` state; the loop never forges a tag. `regex-spec`'s checks visit only the walk's real IDs, so they cannot see it.

**The fix (accepted, A-57).** Both statements take `(hU : dfa.UStart (dfa.getCachedState c j))` immediately after `(hj : j.isStart = true)`.
The caller P20.17n5 has it from `FwdMid.held` and `FwdMid.tags` through `held_ustart` (`Hybrid/Search.lean`, session 428). The alternative
`hheld : Cache.Held dfa c j` (with `held_ustart` restated in `Dfa.lean`) was offered and not chosen.

### PR-60 `TwoWayAgrees` (P20.19) is false as printed, and the review's repair is false too unless the haystack is bounded (2026-12-01, session 437, status: accepted, A-58, option A)

**What is false.** `Meta.TwoWayAgrees` as PLAN.md P20.19 prints it quantifies over every `Memchr.memmem.Finder` record, so over the record `⟨"a", .empty⟩`:
searching `"b"` on `[0, 1)` gives `some 0` and `findNaive` gives `none`. Its negation is provable, so `Regex.searchHalfWith_spec`, `Regex.isMatchWith_spec` (P20.19) and
`RegexMatcher.findCandidateLineWindow_spec`, `RegexMatcher.shortestMatchAt_spec` (P20.20), the four theorems that take `htw : TwoWayAgrees`, hold of anything. This is the user's
review finding (PLAN.md "Phase 20 review findings (2026-11-30)", "P20.19: the proposed TwoWayAgrees premise is false"). **A second fact, not in the review:** the repair the review
suggests first (quantify over needles, `(Finder.new needle).find h start stop = findNaive h needle start stop`, with or without `0 < needle.size`) is **also false**, when `h` is any
`ByteArray`.

**Why.** (1) The first: `Finder` has two fields, `needle` and `kind`, and `find` reads `kind`; nothing ties them. (2) The second: `Memchr.memchr`'s Lean body (the definition the kernel and
`LeangrepProofs` see; the C shim is only its implementation) is `Memchr.findByte`, which clamps `stop` to `hay.size` and then reads `stop.toUSize`. For an array of `USize.size + 1`
bytes that is `1`: the search covers `[0, 1)` and nothing else. `Finder.find` calls `memchr` for a one-byte needle (`.oneByte`), and the packed-pair prefilter of Two-Way
(`Prefilter.find`) calls it for every candidate. The `-- unreachable: a ByteArray's size fits in a USize` of `findByte` is reachable in the logic: `ByteArray.mk ⟨List.replicate USize.size 98 ++ [97]⟩`
exists. Phase 13's own memchr theorems say so (`LeangrepProofs/Memchr.lean` header: `hay.size < USize.size` "is true of every array at run time and not provable in Lean"); `TwoWayAgrees`
and the local `hTW` of `Choice.find_exact` (P13.26) quantify over every `h` and carry no such bound. `find_exact` has `hsz : hay.size < USize.size` for the haystack it searches, so the bound
is available where `hTW` is used.

**Evidence** (all run with `lake env lean` from the worktree root, or natively where the file says so; `.lake/p20/R20/`):
- `TwoWayFalse.lean`, `TwoWayFalse.out`, `TwoWayFalse.exit`: the review's block, `(some 0, none)`, exit 0.
- `NotTwoWayOld.lean`, `.out`, `.exit`: P20.19's and P20.20's blocks as printed now, and `not_TwoWayAgrees_old : ¬ TwoWayAgrees` on the printed definition, exit 0, axioms `[propext, Classical.choice, Quot.sound]`.
- `Oversized.lean`, `.out`, `.exit`: `not_unbounded : ¬ ∀ (needle h : ByteArray) (start stop : Nat), 0 < needle.size → (Finder.new needle).find h start stop = findNaive h needle start stop`,
  proved with no `sorry`, axioms `[propext, Classical.choice, Quot.sound]` (`h` is `USize.size` bytes of `98` and one `97`, needle `[97]`: `Finder.new` gives `.oneByte`, `memchr` gives `none`, `findNaive` gives `some USize.size`).
  The same reading says the finders `Choice.new` makes for `.memmem` (two or more bytes) disagree with `findNaive` on oversized arrays whenever they have a prefilter; not proved. If so, the unbounded local `hTW` of P13.25 to P13.27 is, in the model,
  a false hypothesis for those finders: the three theorems stay true, but `htw` turned into that `hTW` would be vacuous again.
- `TwoWayNew.lean`, `.out`, `.exit` (native: `build.sh`; the interpreter has no `memchr`): the constructor's finders agree with `findNaive`. The review's needle and haystack: `Finder.new "a"` gives `none`, `findNaive` `none`; the empty needle: `some 0` and `some 0`;
  every needle of 0 to 5 bytes and every haystack of 0 to 8 bytes over `{a, b}`, every `start` and `stop` in `[0, 11)`: 3,833,522 comparisons with a nonempty needle, 0 mismatches, and 61,831 with the empty needle, 0 mismatches.
- The tested form already exists twice. `Tests/Memchr.lean`, `generated` (suite `memchr`: `memchr: 193550 passed, 0 failed, 0 skipped`, `memchr.out`): for each of 10,000 generated inputs, `checkEq "find …" (memmem.find hay needle start stop) (findNaive hay needle start stop)`
  (`memmem.find` is `(Finder.new needle).find`) and three `checkEq "finder from …"` with `Finder.new needle`: 40,000 comparisons by the code (the suite prints no count for them; empty needles and ranges up to two past the end are among them; haystacks are at most 3,000 bytes).
  And `Tests/AutomataPrefilter.lean`, check `automata-prefilter/contracts/memmem/two-way`: `Finder.find` against `findNaive` for the finders `Choice.new` builds, every `start` and `stop`: 94,648 comparisons, 0 mismatches (`automata-prefilter.out`, line 21; floor 10,000).
- `PrefilterBdd.lean`, `.out`, `.exit`: the whole of `LeangrepProofs/RegexAutomata/Util/Prefilter.lean`, copied, with the edits of option A below, and the new statements of P20.19 proved on it: exit 0, no `sorry`, every axiom guard of the module passes. It holds `TwoWayAgrees`, `TwoWayAgrees.hTW`,
  `Choice.find_start_ge` (two lines: `(Choice.find_exact …).1 h`, then the first conjunct of `OccursIn`) and the two call sites as `example`s (`Choice.find_start_ge … (htw.hTW kind needles c hc)`, `Choice.find_sound_skip … (htw.hTW kind needles c hc)`); option B's text with the same lemma proved.
  `DeriveTWUnbounded.lean` is the same lemma for the unbounded forms (A′ below, B without the bound): exit 0.
- `StmtsR20.lean`, `.out`, `.exit`: both blocks as PLAN.md would print them after PR-60 and PR-61, typechecked with `sorry` (exit 0, 8 `declaration uses 'sorry'` warnings: 5 theorems and `find_start_ge` of the old blocks, the new `TwoWayAgrees.hTW` and `RegexMatcher.CacheOf.bridge`);
  `StmtsOld.lean`, `.out` is the same for the blocks as they are now (exit 0, 6 warnings).

**Why the port is not at fault.** No haystack of `USize.size` bytes exists at run time (Phase 13's `hsz`, the third tested hypothesis of the phase's introduction); the constructor's finders agree with `findNaive` on every case run (above). The statement was one the port cannot meet, not a bug.

**Options** (the first is recommended). The `hTW` that `Choice.find_exact`, `Choice.find_sound_skip` and `Choice.find_start_ge` take is local (`∀ finder, c = .memmem finder → …`); every option below gives it from `htw` by `TwoWayAgrees.hTW` (proved in `PrefilterBdd.lean`: `Choice.new_eq_memmem` gives `finder = Finder.new needles[0]!` and `0 < needles[0]!.size`, and `(Finder.new n).needle = n` is `rfl`).

- **A (recommended): quantify over needles, with `0 < needle.size` and `h.size < USize.size`; the local `hTW` of the three Phase 13 theorems gets the same bound.**
  ```lean
  /-- Memchr's Two-Way search agrees with the naive one on every finder `Finder.new` builds, on every haystack a `USize` can index:
  tested, not proved (PLAN.md Phase 13, `hTW`; PR-60). -/
  def TwoWayAgrees : Prop :=
    ∀ (needle h : ByteArray) (start stop : Nat), 0 < needle.size → h.size < USize.size →
      (Memchr.memmem.Finder.new needle).find h start stop = Memchr.memmem.findNaive h needle start stop
  /-- `TwoWayAgrees` gives the local `hTW` of `Choice.find_exact` and `Choice.find_start_ge`, for a choice `Choice.new` built (PR-60). -/
  theorem TwoWayAgrees.hTW (htw : TwoWayAgrees) (kind : MatchKind) (needles : Array ByteArray)
      (c : Util.Prefilter.Choice) (hc : Util.Prefilter.Choice.new kind needles = some c) :
      ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop := by sorry
  ```
  (P20.19's first block, directly after `TwoWayAgrees` and before `Regex.CacheOf`; the proof is five lines, `PrefilterBdd.lean`.) `0 < needle.size` because that is all `Choice.new_eq_memmem` gives and all Two-Way is asked for; the empty needle also agrees (`some start` on both sides: `TwoWayNew.out`, and by reading `Finder.find` and `findNaive`)
  but is not needed, and a smaller premise is a stronger theorem. Without the positivity the premise is also true, and `DeriveTWUnbounded.lean` (`OptA'`) shows the derivation; the choice is only what the tested hypothesis names. The three Phase 13 statements change by the bound (their proofs by one token each):
  ```lean
  -- Choice.find_memmem_exact (P13.25): hTW and a new last binder
      (hTW : ∀ (h : ByteArray) (start stop : Nat), h.size < USize.size →
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
      (hay : ByteArray) (span sp : Span) (hsz : hay.size < USize.size) :
  -- (its proof: `rw [hTW _ _ _ hsz, hneedle, Option.map_eq_some_iff]`)
  -- Choice.find_exact (P13.26) and Choice.find_sound_skip (P13.27): hTW
      (hTW : ∀ finder : Memchr.memmem.Finder, c = .memmem finder → ∀ (h : ByteArray) (start stop : Nat),
        h.size < USize.size → finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop)
  -- (find_exact's memmem case: `(hTW finder rfl) hay span sp hsz`; find_sound_skip's proof unchanged)
  ```
  and `Choice.find_start_ge` (P20.19, new) is printed with the same bounded `hTW`. Nothing else reads these three theorems: `grep` finds them only in `Prefilter.lean`, a comment in `Hybrid/Dfa.lean` and the test docstrings. A weaker hypothesis, so a stronger theorem: an unbounded `hTW` still gives the bounded one.
- **A′: the same premise and lemma, no change to Phase 13.** P20.19 adds bounded copies of the three theorems (`Choice.find_memmem_exact_bdd`, `Choice.find_exact_bdd`, `Choice.find_sound_skip_bdd`, about 70 lines, the proofs those of P13.25 to P13.27 with `hTW _ _ _ hsz`) and uses them. Closed tasks keep their printed text; the module has two forms of each theorem. Not typechecked as copies (the retrofit is, `PrefilterBdd.lean`).
- **B: keep a `Finder`, and require that it came from the constructor** (the review's alternative).
  ```lean
  def TwoWayAgrees : Prop :=
    ∀ (finder : Memchr.memmem.Finder), finder = Memchr.memmem.Finder.new finder.needle → 0 < finder.needle.size →
      ∀ (h : ByteArray) (start stop : Nat), h.size < USize.size →
        finder.find h start stop = Memchr.memmem.findNaive h finder.needle start stop
  ```
  Equivalent to A (take `finder := Finder.new needle`, and conversely `needle := finder.needle`); `TwoWayAgrees.hTW` is proved (`PrefilterBdd.lean`, `OptB`) with `rw [hf]; rfl` for the constructor equation. It needs the same retrofit or A′. One more line to read, and the tested form (`Tests/Memchr.lean`) is the needle form: not preferred.
- **C: the review's first repair as written (no bound on `h`).** Not an option: `Oversized.lean` refutes it.

**What changes** (if A). PLAN.md P20.19: the printed `TwoWayAgrees` (above), the lemma `TwoWayAgrees.hTW` (new, printed with `sorry`), `Choice.find_start_ge`'s `hTW` (bounded); "How": `Pre.fromPrefixes` ("with `htw.hTW kind needles c hc` as its `hTW`"), the `hmono` bullet ("`htw : TwoWayAgrees` gives its `hTW` by `TwoWayAgrees.hTW`"); "Run first" also names the two tested checks (`automata-prefilter/contracts/memmem/two-way` and suite `memchr`); "Done when": the lemma compiles with its axiom guard; a line saying the three Phase 13 theorems are edited (the bound) and their guards still hold.
`LeangrepProofs/RegexAutomata/Util/Prefilter.lean`: the three statements above (P20.19's session does it; `PrefilterBdd.lean` is the typechecked result). P20.20: no printed change from this proposal (its four statements keep `htw : Meta.TwoWayAgrees` and feed it to P20.19's). The introduction's list of tested hypotheses: "`TwoWayAgrees` (Phase 13's `hTW`: on the finders `Finder.new` builds, for haystacks of fewer than `USize.size` bytes)". `Tests/`: no change needed;
P20.19 may add a named, floored check for the premise in suite `memchr` (a tally of the `find` and `finder from` comparisons of `generated` with a nonempty needle, `memchr/TwoWayAgrees`, floor about 95% of its count) so a loop that stops running cannot pass silently; the existing `automata-prefilter/contracts/memmem/two-way` is the constructed-finder run the review asks for.

**Until Q-72 is answered** P20.19 and P20.20 wait (they print `TwoWayAgrees`); everything before them is unaffected. Found by the user's review (the false record); the oversized-haystack fact and the repair by session 437.

### PR-61 The candidate offset has no bounds, and the matcher's cache history has no size premise (P20.20) (2026-12-01, session 437, status: accepted, A-58, option A)

**What is too weak.** Two statements of P20.20, both from the user's review ("P20.20: two gaps in the matcher statements").
(1) The `.candidate i` branch of `RegexMatcher.findCandidateLineWindow_spec` says only `∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b`. A matcher that always answers `.candidate 0` meets it for every window with `pos > 0` (`s < 0` is never true), whether or not the window has a match.
`Searcher/Core.lean`'s `findByLineFast` uses the offset to locate a line (`Lines.locate buf lineTerm (Match.zero i)`), confirms it, and continues from `line.end`: an offset before the window makes it re-read earlier lines and, when `line.end ≤ pos`, stop advancing.
(2) `RegexMatcher.CacheOf`'s five search constructors admit an earlier call on any haystack. The `Regex.CacheOf` constructors of P20.19 that the bridge needs ("The caches", P20.20's "How") take `hsz : input.haystack.size < USize.size` and `hno : input.anchored = .no` of each earlier search, so the bridge cannot be proved: the bound on today's call says nothing of yesterday's.

**Why.** (1) The branch is an implication about matches that start before `i`; nothing says where `i` is. (2) Each matcher constructor runs one meta search on a cache, as in the table; `Regex.CacheOf` has a constructor for each, with the size premise.

| `RegexMatcher.CacheOf` constructor | what `Matcher` runs (`Leangrep/GrepRegex/Matcher.lean`) | `Regex.CacheOf` constructor | input | cache |
|---|---|---|---|---|
| `findAt` | `m.regex.searchWith (input hay pos)` | `search` | `(Input.new hay).setRange pos` | main |
| `shortestMatchAt` | `m.regex.searchHalfWith (input hay pos)` | `searchHalf` | the same | main |
| `capturesAt` | `m.regex.searchCapturesWith (input hay pos) caps.caps`, which is `searchSlotsWith` on `(caps.caps.setPattern none).slots` | `searchSlots` | the same | main |
| `findWindow` | `m.regex.searchWith (window hay start)` | `search` | `{ (Input.new hay).setRange start with haystackStart := start }` | main |
| `findCandidateLineWindow` | with a fast line regex `re`: `re.searchHalfWith (window hay start)` on `fastLine.getD re.createCache`; without: `m.regex.searchHalfWith (window hay start)` | `searchHalf` | the window | fast (the main cache is left alone) / main |

Every input has `anchored = .no` (`Input.new`; `setRange`, `window` keep it), so `hno` is free; the haystack is `hay`, so `hsz` of the earlier call is `hay.size < USize.size` and nothing more. A span the panic branch of `Input.setSpan` rejects (`pos > hay.size + 1`) gives `default`, whose haystack is empty and whose `anchored` is `.no`
(`Imp.lean`, `Imp.out`: `(default : Input).anchored == .no` is `true`, its haystack size `0`, and `(Input.new "abc".toUTF8).setRange 9 = default` is `rfl`; the output also holds the panic message the interpreter prints), so the constructors need no `pos ≤ hay.size`. The fast cache is `some` whenever the matcher has a fast regex (`create` makes it; no constructor drops it), so `getD` never makes a new one under `CacheOf`.

**Evidence** (`.lake/p20/R20/`):
- `Candidate.lean` (native: `build.sh`), `Candidate.out`, `Candidate.exit`: `matcherTests`' corpus (the same seeds and generators), every window start `pos`, the real `findCandidateLineWindow`: 38,093 windows, 16,656 `none`, 20,473 `.confirmed`, 964 `.candidate`, 0 errors;
  every `.candidate i` and every `.confirmed i` has `pos ≤ i ≤ hay.size` (0 violations; 864 of the candidates have `pos > 0`, 108 have `i = hay.size`, none has `i = pos`). The negative control: at the 35,396 windows with `pos > 0`, the printed oracle's candidate condition accepts the answer `.candidate 0` (35,396 times) and `pos ≤ i ∧ i ≤ hay.size` rejects it (35,396 times).
- `BridgeR20.lean`, `.out`, `.exit`: option A's blocks (below), and `RegexMatcher.CacheOf.bridge` **proved** by induction on the history (the main cache's `Regex.CacheOf`, and the fast one's, with successive calls on different haystacks: each constructor's own `hsz`), with the helper lemmas `inputNew_ok` and `window_ok`: exit 0, no `sorry` in them, axioms `[propext]` and `[propext, Classical.choice, Quot.sound]`. The only warnings are the statements' `sorry`.
- `StmtsR20.lean`, `.out`, `.exit`: both blocks as they would be printed, typechecked with `sorry`: exit 0 (see PR-60).

**Why the port is not at fault.** (1) The candidate is the end of a half match of the fast regex on the window (`candidateLine`), whose span is `[start, hay.size]`; a half match's end is inside its span (`Candidate.out`). The consumer needs exactly what the statement now says. (2) The searcher's haystacks are buffers in memory.
`USize.size` is the same bound `hsz` already is (introduction's third tested hypothesis), now on each haystack of a history; the matcher never searches one of `USize.size` bytes.

**Options.**
(1) **A (recommended): the review's text.**
```lean
    | .ok (some (.candidate i)) => pos ≤ i ∧ i ≤ hay.size ∧
        ∀ s e, WindowMatch hir hay pos s e → s < i → ∀ j, s ≤ j → j < i → hay[j]! ≠ b
```
The two new conjuncts are provable from P20.19's `HalfSpec` on the half search that gave `i`: its `some hm` case has `InputMatch … hm.offset`, which gives `input.start ≤ s`, `hm.offset ≤ input.end` (here `pos` and `hay.size`), and `Matches.le` gives `s ≤ hm.offset`. They hold with or without a fast regex (the main regex's `.confirmed` branch already has them through `WindowMatch`). There is no other option worth printing: `pos < i` is not what the code promises (an empty match at `pos`).
`matcherTests` (not edited here): the oracle's `.candidate` line becomes `| .ok (some (.candidate i)) => pos ≤ i && i ≤ hay.size && ms.all fun (s, _) => …` (the bound outside `ms.all`, so a window with no match is checked too), moved into a small function `candidateOk hay pos i ms` of its own, and a control tally
`findCandidateLineWindow_spec/control` that requires `!candidateOk hay pos 0 ms` at every window with `pos > 0` (35,396 cases; floor 33,600); `findCandidateLineWindow_spec`'s floor stays.
(2) **A (recommended): each constructor takes `(hsz : hay.size < USize.size)`, and the bridge is printed.**
```lean
  inductive RegexMatcher.CacheOf (m : RegexMatcher) : RegexCache → Prop
    | create : RegexMatcher.CacheOf m (Matcher.newCache m)
    | findAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
        RegexMatcher.CacheOf m (Matcher.findAt m hay pos c).1
    | shortestMatchAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
        RegexMatcher.CacheOf m (Matcher.shortestMatchAt m hay pos c).1
    | capturesAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (caps : RegexCaptures) (c : RegexCache)
        (h : RegexMatcher.CacheOf m c) : RegexMatcher.CacheOf m (Matcher.capturesAt m hay pos caps c).1
    | findWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
        RegexMatcher.CacheOf m (Matcher.findWindow m hay start c).1
    | findCandidateLineWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache)
        (h : RegexMatcher.CacheOf m c) :
        RegexMatcher.CacheOf m (Matcher.findCandidateLineWindow m hay start c).1
  /-- The history of a matcher's cache is a history of each regex's cache (PR-61): the main regex's, and the fast line regex's when
  the matcher has one. -/
  theorem RegexMatcher.CacheOf.bridge (m : RegexMatcher) (c : RegexCache) (h : m.CacheOf c) :
      Meta.Regex.CacheOf m.regex c.regex ∧
      ∀ re, m.fastLineRegex = some re → ∃ fc, c.fastLine = some fc ∧ Meta.Regex.CacheOf re fc := by sorry
```
(`Regex.CacheOf`'s constructors keep their printed text; the bridge's proof is `BridgeR20.lean`, about 40 lines: `create` is `Regex.CacheOf.create`; the four main-cache constructors are `search`, `searchHalf`, `searchSlots`, `search` with `inputNew_ok` and `window_ok`; the fast-line case splits on `m.fastLineRegex`.)
(2) **B: prove that a search on an oversized input keeps `Regex.CacheOf` anyway.** Not plausible from the code. The PikeVM's `Wf` is kept by `searchImp_inv_inp` only with `hmono` (the prefilter's candidate is not before the span's start), which is the induction measure of `searchLoop_wf_inp` (`input.end + 1 - pos`), and `hmono` for the prefilter `Core` builds is `Choice.find_start_ge`, which needs `hsz`; and for an oversized array `memchr` wraps (`Oversized.lean`), so `hmono` is plausibly false in the model, not only unproved.
(The lazy DFA's invariant needs no size bound: `DFA.trySearchFwd_spec`'s second conjunct.) So B would reopen P20.16, which is closed, and would still need a measure that does not exist. Not preferred.
Note, not a finding: `Matcher.findCandidateLine` (the whole-haystack version) is a sixth searching method with no `CacheOf` constructor. Nothing under `Leangrep/` calls it on a `RegexMatcher` (the searcher uses `findCandidateLineWindow`; the tests call it), so the history is closed over the calls the port makes; if a caller is added, its constructor is `findCandidateLine (hay) (hsz) (c) (h)`, with `Matcher.candidateLine m (Input.new hay) c` as its one search.

**What changes** (if A and A). PLAN.md P20.20: the five constructors and the `.candidate` branch as above, `RegexMatcher.CacheOf.bridge` printed after the inductive; "How", "The caches": "`RegexMatcher.CacheOf.bridge` (statement above, proved by induction on the history; each constructor's `hsz` gives the `Regex.CacheOf` constructor's; the fast cache is `some` whenever the matcher has a fast regex)"; "How", `findCandidateLineWindow_spec`: the sentence that `pos ≤ i ∧ i ≤ hay.size` comes from P20.19's `HalfSpec` on the half search (`InputMatch`'s bounds and `Matches.le`); "Run first" and "Done when" unchanged except that the theorems and the bridge compile.
The introduction's list of tested hypotheses: "the haystack bound `hay.size < USize.size` (Phase 13's `hsz`), of each haystack in a cache's history as well as of the one searched". `Tests/RegexSpec.lean`: the `matcherTests` oracle as in (1). No port file changes. Another statement of P20.20 changes with PR-60 only through P20.19.

**Until Q-73 is answered** P20.20 waits (it prints both). Found by the user's review; the table, the proved bridge and the checks by session 437.

### PR-62 Where the port still loses to rg, by unit cost, and what would close it: a profile of every cost class, three prototypes, eleven candidates (2026-12-01, session 453, status: accepted for planning, A-59: items 1 and 2 planned as PLAN.md P21.1 to P21.3, A-61; items 3 to 6, 8 and 9 are briefs of Phase 21; Q-77 answered, A-60; Q-76 answered, A-62: equality; items 3 and 4 measured and item 3a's equality proved in a probe, PR-63, which corrects this proposal's estimate for them)

Asked by the user: "profile and evaluate the execution of leangrep. The goal is to find ways to optimize the code to at least ripgrep's
performance, if not better for a single thread at least. If possible, take advantage of the proven theorems". A measurement session, as
session 220 was for PR-20: **no file under `Leangrep/`, `LeangrepProofs/`, `Tests/`, `scripts/` or `c/` changed**, the prototypes are scratch
programs linked against this tree's objects, and nothing is planned. Binary `e0f1032e37dbbbb7` (HEAD `5944221`), rg 15.2.0, the corpus of
every Phase 18 table. Evidence: `/home/semar/.cache/leangrep-baselines/session453-profile/` (the two bench outputs, `pstat.txt`, the
profiles, the allocation samples, `floor/Floor.lean`, `swar/Swar.lean`, `hello/`, `table.md`). PROGRESS.md "Session 453" has the table.
**The numbers are survey quality**: five runs a case at a 1-minute load of 1.5 to 2.3, not a gate schedule; instruction counts
(`perf stat`, user space, three runs) are the stable column. PR-21 to PR-28 and NP-1 to NP-7 are cited, not derived again.

**Where it stands.** 3.17 times rg on the geometric mean of the 54 cases (medians of five; 2.93 on the first 47), as session 255 left it
(3.13 and 2.90): Phases 19 and 20 moved nothing but `one_unicode_boundary` (645 to 560 ms; P20.15's half search on the PikeVM is the likely reason, not checked). No case is
at rg. In instructions the port runs 1.3 to 12.4 times rg's.

**The gap by unit cost.** Each case's `leangrep - rg` splits into six costs. Unit costs are (time - start-up) ÷ count on `one.txt`
(15,593,146 bytes, 797,435 lines) unless a row says otherwise.

| Cost | leangrep | rg | Cases it decides | What it is |
|---|---:|---:|---|---|
| Start-up, every run | 4 ms, 19.4 M instructions (`--version`) | 1 ms, 1.0 M | all 57; half the gap of the cases under 20 ms | 16.5 M instructions are module initialisers, before `main` (a Lean program that prints one line is 2.8 M; the same program with `import Leangrep` is 19.3 M) |
| A matching line, counted (`-c ''`, `-c .`, `-c e`) | 560 ns, 6,650 instructions, 36.2 allocations | 33 ns, 540 instructions | `one_every_line` 14x, `one_count_dense`, `one_count_invert_dense`, `ctl_short_lines` | allocation: the searcher's round 14.2 a line, the lazy DFA's search 10, the sink 3.9, `Lines.locate` 2, the matcher's wrappers 6 |
| A line printed (`-n -v`) | 540 to 560 ns, 25.8 allocations | 69 to 75 ns | `one_invert`, `out_invert_*`, `json_invert_*` (2.2x in instructions) | `StandardSink.matched` 12 allocations a line, the invert loop 5 |
| A match iterated (`--count-matches e`, `-c -o`, `-o -r`, `-U -c`) | 470 ns (a literal byte), 1.9 µs (`[A-Z]\w+`), 380 ns (`-U`) | 31 ns, 177 ns, 38 ns | `one_count_matches_dense` 12x, `one_only_matching_dense` 10x, `one_dense_captures`, `ml_dense_*` | 24 allocations a match on the prefilter path, its line's share included (`Input.new` 2.6, `tryFindIterAt` and its closure 6, two `Option`s, two `Match`es); on the lazy DFA `fwdAfter` makes a `some` for every byte read in a match state (PR-22 item 2) |
| A line counted for `-n` | 267 ps a byte: 4.2 ms the file, 7.7 ms in a tree search | under 0.1 ns a byte | every `-n` case: 20% of `tree_literal`, 29% of `one_alternate`, 24% of `one_surrounding_words`, 19% of `one_dense` | `Lines.countFrom` is one compare and one branch a byte |
| A file searched in a tree | 32 µs (`tree_literal - tree_files`, 746 files) | 7 µs | the 11 `tree_*` search cases, 2.5 to 3.7x | the line count above (7.7 ms of the 24); 9,300 system calls where rg makes 5,700 (2,516 `stat`, 939 `fstat`, 778 `fcntl`, 2,848 `read`); allocation |
| A byte scanned | lazy DFA 1.65 ns; `memmem` at rg's speed (`one_literal`: 15 M instructions over start-up, rg 7.5 M, both under 3 ms); Rabin-Karp skip scan 0.6 ns | lazy DFA about the same (`\p{Greek}`: both 26 to 30 ms a file); Teddy 0.1 to 0.2 ns | `one_literal_casei` 18 vs 5 ms, `one_alternate` 20 vs 4, `one_alternate_casei` 41 vs 7, `tree_alternates*`, `one_needles_*` 50 to 62 vs 8 to 10 | where the port has rg's algorithm it has rg's speed; where rg has a vector searcher the port has a scalar one (NP-2) |
| A regex compiled | `start_unicode` 36 ms | 8 ms | `start_unicode*`, and 28 ms of `one_no_literal`'s 50 ms gap and of `tree_no_literal`'s | PR-26; the allocator and reference counts are about 40% of its samples |

Not in the table because nothing new was found: the PikeVM where rg has the one-pass DFA and the backtracker (`one_unicode_boundary`
560 vs 145 ms, NP-1), Aho-Corasick's contiguous NFA (`one_words_10k` 193 vs 52, NP-4, PR-27), the walker (`tree_files` 17 vs 9 ms, of
which 3 are start-up).

**Three prototypes** (scratch; counts checked against rg). **In-process times**: they leave out start-up and reading the file, which
are about 10 ms of a whole run here (`one_miss`, a run that only reads and skips, is 10 ms; rg's is 5).

1. **A matching line can cost about what it costs rg, for a regex on the lazy DFA with no prefilter** (`floor/Floor.lean`, `run2.txt`,
   `run3.txt`; `one.txt`, best of three). The matcher's entry alone, as `findByLineFast` calls it (`findCandidateLineWindow`, then one
   `memchr`), is 219 to 233 ns a line for `''` (175 to 186 ms) and 217 to 236 for `.` (145 to 157 ms). The same loop on **the lazy DFA's
   tables read without a write** (`fastGo`: start state from `cache.starts`, transitions from `cache.trans` and `classes`, the answer a
   `Nat`: 0 "not decided here", 1 no match, `n + 2` a match ending at `n`; the port's search runs only on 0) is **24 to 26 ns a line for
   `''` (19.9 to 20.9 ms) and 30 to 32 for `.` (20.4 to 21.7 ms)**, with 1 and 34 of 797,435 and 665,967 searches left to the port's path
   (the transitions not yet in the cache).
   - **Checked, not only counted** (row 8 of `run3.txt`): every call made twice, the read-only answer against the offset the port
     returns. `''`: 797,434 calls decided, 0 differ; `.`: 665,933, 0; `[A-Z]\w+`: 184,331, 0; `\p{Greek}`: 2,594, 0.
   - **What it is not.** The loop has no `Lines.locate` (one `memchr` for the line's end), no sink, no line number, no binary check, and
     it does not update `Cache.bytesSearched` or `progress` (a real one must: the give-up heuristic reads them). Against rg's whole run
     of `-c ''` (28 to 31 ms) it stands at about 20 + 10 = 30 ms before any of that is added: **a floor near parity, not a result**.
   - **Where it does not apply.** It covers a `Core` with a lazy DFA and no prefilter: of the bench, the line searches of
     `one_every_line`, `ctl_short_lines` and `one_only_matching_dense`. A `Pre` strategy (`e`, `fn`, a literal) and a `Core` with a
     prefilter never reach it. For `[A-Z]\w+` it gives 390 to 182 ns a line; for `\p{Greek}` it is slower than the port (15.5 against
     9.1 µs a line) because its byte loop is on `Nat` with checked reads: a real one keeps `scanFwdFast` for the bytes.
   - **The floors beside it**: a line located by `Memchr.memchr` alone 9 ns (7.6 to 7.8 ms the file, the `Option` included); `-c e` by
     two `memchr`s a matching line 4.3 ms, 22 ns a line (the port's matcher entry for `e`: 90 to 97 ns with one `memchr`, 120 to 128
     with `Lines.locate`; the whole path 420); a byte loop that counts the lines holding `e` and allocates nothing 8.0 to 9.5 ms.
2. **Eight bytes a step, in Lean** (`swar/Swar.lean`, `run.txt`, `run2.txt`; the word composed from eight `uget`s, which clang loads as
   one; the classic zero-byte test; a multiply to sum the lanes). The file's 797,435 terminators counted in 1.06 to 1.13 ms against
   4.10 to 4.17 ms for `countFrom`'s loop. A C loop built `cc -O2` takes 1.52 ms, one libc `memchr` a line 3.97 ms. A branch-free byte
   loop (`acc + (((b ^^^ t).toUSize - 1) >>> 63)`) gains nothing (292 ps a byte): clang does not vectorise either form. **The same step
   scanning for any of two bytes (`q`, `Q`) runs at 81 ps a byte (1.28 ms the file) and for any of four (`U`, `L`, `B`, `S`) at 119 ps
   (1.86 ms)**, against about 550 ps for the Rabin-Karp skip scan (`findSkipFrom`, 48% of `one_literal_casei`) and rg's 2 to 5 ms for
   the whole of those searches. It finds candidates only: what verifying them costs (159,681 positions hold one of the four bytes)
   was not measured.
3. **Start-up is three constants** (`hello/`, `initalloc.txt`: allocations before `main`, sampled with gdb, by module initialiser):
   `RegexSyntax.Unicode` 30.0% (`SimpleCaseFolder.new`, a constant, forces the `caseFoldingSimple` thunk: the case-folding table is decoded
   on every run, `--version` included), `Ignore.Gitignore` 22.6% (`excludesFileRe` compiles a regex), `Dfa.Determinize` 12.4% (`alwaysMatch`
   and `neverMatch` build two dense DFAs). In Rust the first and third are functions and the second a lazy static. `LeangrepProofs` names
   none of them. **Not built: the gain is an estimate**, 1.5 to 2 ms of the 3 ms (two thirds of the initialisers' work by allocation
   share, which is not their share of time). It would not reach a search under `-i`: `Hir.Translate.caseFoldChar` reads
   `SimpleCaseFolder.new` whenever the flag is set, and only then (read in the code). "2.98 on the geometric mean with 2 ms off every
   case" is arithmetic on the table, not a measurement.

**The ten cases above 5 times rg, and what each needs** (items below; "measured" means a prototype ran that case's path):

| Case | Its path | Items | Evidence |
|---|---|---|---|
| `one_every_line` (`-c ''`), `ctl_short_lines` (`-c .`) | `Core`, lazy DFA, no prefilter; a line counted | 3a, 4 | entry measured (219 to 26 ns); round and sink extrapolated from the floors |
| `one_count_dense` (`-c e`), `one_count_invert_dense` (`-c -v e`) | `Pre` (a byte); a line counted, or the lines between | 3b, 4 | floors only (22 ns a line by two `memchr`s); nothing of the port's `Pre` path prototyped |
| `one_invert`, `out_invert_8m` (`-n -v zzzzqqqq`) | no match: the invert loop and `StandardSink` | 4 (invert), 6 | counts only (25.8 allocations a line); no prototype |
| `one_count_matches_dense` (`--count-matches e`) | `Pre`; every match iterated | 5 | counts only (24 allocations a match) |
| `one_only_matching_dense` (`-c -o '[A-Z]\w+'`) | `Core` no prefilter; line search, then forward and reverse lazy DFA for each match | 3a, 5 | line entry measured (390 to 182 ns a line); the match search not |
| `one_dense_captures` (`-o -r '$1' '(f)n\b'`) | `Core` with a prefilter; captures on the PikeVM | 5, NP-1 | none new |
| `ml_dense_4m` (`-U -c 'x\n'`) | multi-line, `Pre` (`memmem`); every match | 5 | none new |

So the claim the prototypes support is narrow: **an allocation-free loop in Lean runs a line at rg's order of cost** (9 to 32 ns
against rg's 33), shown for one engine path; that the other nine cases get there is an extrapolation from the same cause (36, 26 and 24
allocations a line or match), not a measurement.

**Candidates, by what stands in their way.**

*Within the rules as they are (pure Lean; Phase 18 rule 1, a theorem for each rewrite):*

1. **Lazy start-up constants.** The three above as thunks or functions (and a look at the next ones: `Core.Flags.Doc.Help`,
   `Core.Flags.Parser.new`, the default file types). About 1.5 to 2 ms on a case-sensitive run, an estimate (prototype 3's limits).
   Every case under 30 ms is below the gate's floor (A-34), so the paired protocol cannot pass it on those: the gate needs a start-up
   reading of its own (Q-78).
2. **`Lines.countFrom` eight bytes a step.** Measured 4.17 to 1.06 ms a file; 5 to 6 ms of each `tree_*` search case (15%), 3 ms of each
   `-n` case on `one.txt`. Its theorem is equality with `countFrom`; the word step needs a lemma by byte lanes, since `bv_decide` is closed
   by lint (Phase 13 rule 8). That lemma is the cost. The alternative is ten lines of C (Q-75).
3. **An entry into the matcher that allocates nothing.** (a) **The lazy DFA read without a write** for `searchHalf` (prototype 1): it
   answers when every transition it meets is in the cache and hands over to the port's search otherwise; about 150 of
   `one_every_line`'s 440 ms. This is PR-22 items 1, 2 and 4 in one definition, and it leaves `Core.searchHalf`'s body alone. Its proof
   is Q-76. (b) **The same for `Pre` and for a `Core` with a prefilter**, which most patterns of the bench are: `Pre.search`,
   `Choice.find` and their `Option`s and `Span`s cost 90 to 120 ns a line for `e` against a floor of 22. Not prototyped.
4. **The searcher's round without the monad's cells** for the common shape (no context, no `-m`, not `--passthru`): the loop's state as
   arguments of a recursion, the matcher called on its cache, the sink called once a line. With item 3a, an estimate for
   `one_every_line` of 30 to 45 ms (the 30 is prototype 1's floor with start-up and the read; `locate`, the sink and the counters come on
   top; rg 28 to 31). Without item 3 it is at most 440 to 290. A control-flow equality with `matchByLineFast` (rule 1: it may quantify
   over instances), as P18.3b's was, which gained 7% for the outer loop alone: the gain is in doing the whole round, `findByLineFast`
   and `callMatcher` included. PR-25's batched scan is the same destination through the `Matcher` `Api`; this item does not change the
   `Api`.
5. **The match iterator the same way** (`tryFindIterAt`, `findIterAtInContext`, the `Input` rebuilt for every match): 24 allocations a
   match to few. Targets `one_count_matches_dense`, `one_only_matching_dense`, `one_dense_captures`, `ml_dense_*`. Not prototyped; the
   per-match searches need the whole match, so item 3a's half search does not serve them (it serves their line search).
6. **The printing sinks** (PR-21 items 3 and 4, accepted, A-42): `StandardSink.matched` at 12 allocations a line, the JSON sink at 2.2
   times rg's instructions. Not prototyped here.
7. **Regex compile** (PR-26), **the one-pass DFA and backtracker** (NP-1), **the contiguous NFA** (NP-4): unchanged by this session's
   numbers. Each moves two to four cases.
8. **A word-at-a-time scan for the first bytes of a small needle set** (prototype 2; PR-23 item 2 proposes a second byte in the scan).
   Seven cases are 2.5 to 6 times rg on the Rabin-Karp skip scan where rg runs Teddy: `one_literal_casei`, `one_alternate`,
   `one_alternate_casei`, `tree_alternates`, `tree_alternates_casei`, `one_needles_dense`, `one_needles_long`. **Whether they can reach rg
   without SIMD is not shown either way.** The candidate scan alone is in rg's range in Lean (81 to 119 ps a byte for two to four
   bytes); the verification of its candidates, needle sets of more first bytes (`-i` on four alternates has eight) and long needles
   (`one_needles_long`, where `verify` is 31% and `checkGroup` 19%) are not measured. A probe that runs the whole search on those seven
   patterns is the next step, before any question about rule 9 for them.

*Needing the user's decision first:*

9. **System calls per file** (the shim, A-18; rule 9 for the C): the reader on `read(2)` and not Lean's `FILE*` handle, and the per-entry
   `realPath` when stdout is a file (PROGRESS.md "Walker stats"). An estimate: 2 to 3 ms of each tree case.
10. **The dense DFA in `meta`** (NP-6, A-44: "it needs to be fast"). Item 3a takes the cost it was to remove (the entry) on the lazy
    path; after item 3a a dense DFA has little left to gain on `one_every_line`. Recommend measuring NP-6 again only after item 3a.
11. **The proof route that uses Phase 20** (Q-76, Q-77): see below.

**The proven theorems: what they give and what they do not.**
- A fast path proved **equal** to the code it replaces inherits the seventeen `primary-spec` theorems with no new statement: the
  matcher still is the matcher `findCandidateLineWindow_spec` and `shortestMatchAt_spec` are about. Items 1, 2, 4, 5, 6 and 8 are of
  this kind and need nothing from Phase 20.
- Item 3a has two routes. **Equality** with `findFwdImp` on the cache it finds: the read-only run is meant to take the transitions
  `fwdLoop` and `fwdAfter` take, and on the four patterns compared it returned the port's offset on every decided call (1,650,292 calls,
  0 differ: prototype 1). That is a run-first check of the result, on unanchored window searches without a prefilter; it is not a
  check of the cache (the port writes `bytesSearched` and `progress`, the prototype does not), so the statement to prove is about the
  result with the cache's counters brought to the same values, and it is not written yet. The induction is over the mutual recursion
  of `fwdLoop` and `fwdAfter` in `LazyM` (PR-22 item 2 called that the hard part; Phase 20's `FwdInv`, `FwdMid` and the loop lemmas of
  P20.17 now exist for it). **Specification**: prove the read-only run against what `DFA.trySearchFwd_spec` states, under `Cache.Ok`.
  That is shorter, and it is where Phase 20 pays, but tier A fixes the leftmost start and *an* end, not *the* end (NP-7), so the
  offset could differ from the port's and "same output" would rest on one new lemma about the searcher: for a matcher with a line
  terminator, the line `Lines.locate` gives depends only on the start. That lemma is tier B's "searcher and locality" in small.
  Recommend equality; ask (Q-76).
- `findCandidateLineWindow_spec` holds for **any** cache `c` with `m.CacheOf c`, not only for the cache the per-line loop would have
  left. (`CacheOf` is "made by a sequence of the matcher's own searches", not a property of the tables: a cache made another way
  needs the statements over `Cache.Ok`, Q-77.) PR-25's obligation (c), "the cache at the stop" equal to the per-line loop's, could therefore be weakened to "a cache that
  satisfies `CacheOf`" **for line selection**, with the same lemma as above. It changes an accepted proposal: Q-77.
- What the theorems do not give: a bound on time or allocation (none is stated), the match bounds (`-o`, `-r`, `--json`, colour:
  NP-7), or anything about the searcher and the sinks, where two thirds of the per-line cost is.

**What reaching rg would take, in order of gain for the work** (the session's recommendation, nothing binding): items 1 and 2 (small,
every case); items 3 and 4 as one step (neither reaches rg alone; `one_every_line` and `ctl_short_lines` are the cases with a measured
entry, so they are the step's first targets); item 5; item 6; item 8's probe. **Whether "at least rg" holds on every case is not
known**: it is supported by measurement for the cost of a line on one engine path, by counts for the other cases above 5 times rg, and
open for the seven cases of item 8, regex compile, `one_unicode_boundary`, the word lists and the tree walk.

### PR-63 Phase 21's step 2 measured: the read-only search checked, a per-line prototype at 2.4 times faster on `one_every_line`, and what holding the work across lines would add (2026-12-01, session 457, status: accepted, option B, A-65; planned, A-66 and A-68: PLAN.md Phase 21 "Step 2: the batched round")

Asked by the user (A-64). Step 2's planning session (PR-62 items 3 and 4; PLAN.md Phase 21, "Step 2"). It did the brief's four
"First" items in a scratch worktree of `e88a67d` (with the collaborator's uncommitted rename in `RabinKarp.lean`, so that the
scratch base binary hashes `506c0a592a5bd06c`, session 456's B). **No file under `Leangrep/`, `LeangrepProofs/`, `Tests/`,
`scripts/` or `c/` changed on `main`.** Evidence: `/home/semar/.cache/leangrep-baselines/phase21-step2-plan/` (`NOTES.md` indexes
it: `ro/` the read-only search and its run-first suite, `bin/` the prototype binaries, `quick*.txt` the timings, `pstat-all.txt`
every case in instructions, `alloc/`, `diag/`, `proof/` the probe, `p4.patch` the prototype's diff). Times below are fastest of
five at a 1-minute load of 2.4 to 6.8 (estimates); instruction counts (`perf stat -e instructions:u`, three runs) are the stable
column.

**1. The read-only search, run first (brief items 1 and 3).** `Search.findFwdImpRO dfa cache input pre earliest` runs
`findFwdImp`'s search on a cache it only reads. Its loops `fwdLoopRO`, `fwdAfterRO` and `fwdFinishRO` follow `fwdLoop`,
`fwdAfter` and `fwdFinish` branch by branch, the prefilter branch and `prefilterRestart` included; a match is kept as its state
and offset, so that a byte read in a match state builds nothing (PR-22 item 2), and made into a `HalfMatch` once at the end.
Where `findFwdImp` would write the cache (a transition or a start state not computed) or fail (a quit byte), it answers
`none`. `findFwdImpFast` is the read-only answer when there is one, else `findFwdImp`. A scratch suite compared them with
`findFwdImp` call by call, **every field of the cache** compared:
- the regex suite's leftmost-first tests (haystacks up to 40 bytes; prefilter on and off; every start of the span, the window's
  origin at 0 and at the start, earliest off and on, twice over; caches that clear at every state and caches whose clear fails,
  one test in three): 554,781 calls decided (396,660 with a match), 283,255 undecided, **0 differences**;
- grep's own matchers (`\n` line terminator; the main regex and the fast-line regex) searching a window from each line start
  of a 29,000-line text, 20 patterns (`''`, `.`, `[A-Z]\w+`, `\p{Greek}`, `\bP[0-9]+\b`, `(?i)\bphase\b`, `^$`, `x*`, ...):
  497,680 decided (339,542 with a match), 4,007 undecided, **0 differences**;
- `findFwdImpFast` equal to `findFwdImp` on all 1,339,723 calls, answer and cache, error paths included.

So A-62's statement holds on these inputs: where the read-only search answers, `findFwdImp` gives the same answer and leaves
the cache it was given with only `bytesSearched` and `progress` moved. Not compared cache for cache: the prototype's entry at
the matcher (`findFwdImpROEnd`, below).

**2. The proof probe (brief item 1).** **Done, beyond the brief's "one step": the whole equality is proved**, by a
subagent of this session, checked by the session (`proof/SearchRO.lean`, 531 lines, 1.3 s to check once its imports are built;
no `sorry`; each of its 17 theorems on `[propext, Classical.choice, Quot.sound]`), **with no hypothesis**: no `FwdNfa`, no
`Cache.Ok`, no `dfa.Wf`, no valid input, no anchored mode. `findFwdImp_ro`: `findFwdImpRO dfa c input pre earliest = some (m, c')
→ (findFwdImp dfa input pre earliest).runOn c = (.ok m, c')`; `findFwdImpFast_eq`: `findFwdImpFast dfa input pre earliest =
findFwdImp dfa input pre earliest`. The core is `fwdLoop_roB` and `fwdAfter_roB`, a joint strong induction on `input.end - at`
over caches `{ c₀ with bytesSearched := b, progress := some ⟨s, p⟩ }` (any `b`, because `searchStart` folds an unfinished
search into `bytesSearched`; any `p`, because `searchUpdate` moves it), with three lemmas that a read of a known entry writes
nothing (`step_known`, `nextEoi_known`, `startState_known`). Two things for the task that prints it: `Search.scanFwdFast_stopped`
is `private` (the file carries a public copy); `goEnd` and `findFwdImpROEnd` are not covered (about 30 lines, as `go_ro`). So
A-62's "try" succeeded: the specification route is not needed.

**3. The prototype (brief items 2 and 4)**, on the real searcher and `SummarySink`, as four binaries, each the one before
plus one change:

| binary | change | `one_every_line` | `ctl_short_lines` | `one_count_dense` | `one_count_matches_dense` | `one_only_matching_dense` | `one_count_invert_dense` |
|---|---|---:|---:|---:|---:|---:|---:|
| base `506c0a59` | | 421 to 422 | 42 to 44 | 76 to 81 | 347 to 360 | 599 to 630 | 137 to 143 |
| p1 `a4d88b0c` | item 4: the round as a recursion on the core; item 3b: `findCandidateLineWindow`'s `Pre` branch searched directly (an `@[inline]` instance body) | 297 | 31 | 44 | 304 | 570 | 134 |
| p2 `e315e85f` | item 3a: the read-only lazy DFA entry in the same body (`findFwdImpROEnd`, restarting the search when undecided) | 223 | 26 | 45 | 313 | 538 | 138 |
| p3 `e7c24826` | the round's state as arguments, not the core; the window as one literal; `@[inline]` on `SummarySink.matched` | 193 | 22 | 38 | 309 | 547 | 134 |
| p4 `c6215d07` | a line located without `Lines.locate`'s two `Option`s when the byte before is a terminator | 173 | 23 | 38 | 312 | 552 | 137 |
| rg | | 30 to 33 | 6 to 7 | 12 | 28 to 30 | 61 to 65 | 16 to 17 |

Every output identical to base's on all 57 cases (`json_invert_*` aside, whose statistics print elapsed time). Allocations a
line, `-c .` on `short_lines.txt`: base 36.2 (session 453), p2 20.6, p3 17.6. The invert path (`matchByLineFastInvert`) was not
prototyped: `one_count_invert_dense`, a named target, does not move.

**4. Every case in instructions** (`pstat-all.txt`). Geometric mean of the 54 against base: p1 0.972, p2 0.973, p4 0.958. Gains:
`one_count_dense` 0.473, `one_every_line` 0.509, `ctl_short_lines` 0.536, `one_needles_dense` 0.830, `one_dense` 0.869,
`one_count_matches_dense` 0.870, `one_words_10k` 0.875, `one_only_matching_dense` 0.891. **Regressions, all from p2**:
`one_alternate_casei` 1.082, `one_no_literal` 1.069, `ctl_words_100_w` 1.051, `tree_no_literal` 1.033, `tree_alternates_casei`
1.027, `one_words_1k` 1.026 (p1 is 0.996 to 1.000 on each). Where the read-only search stops undecided (states still being
built, or start states not yet computed for a prefilter's restart), p2 throws its scan away and runs `findFwdImp` from the
start: the brief's "the read-only entry must cost nothing where it does not apply" fails. That this is the cause is an
inference (p1 against p2 places the regressions in the read-only branch; nothing counted the undecided calls on these six
cases): the next planning session counts them first. **If it holds, the entry must hand over in the middle**: the read-only loop returns where it stopped (position, state, match so far) and `fwdLoop` goes on from there, on the
cache with the search's progress set. The equality to prove becomes "the read-only prefix, then `fwdLoop` from its stop, is
`findFwdImp`", of which the probe's lemma (finding 2) is the case with no stop: one more case of the same induction.

**5. Where the rest of a line goes** (`one_every_line`, `perf stat -r 5`, task-clock and instructions; the two middle rows
are ceilings, not designs):

| binary | task-clock ms | instructions |
|---|---:|---:|
| base | 455 | 5,215,552,872 |
| p4 | 172 to 182 | 2,657,110,170 |
| p4 without the per-line counter write (the entry reads the lazy DFA's cache by projection and leaves `bytesSearched` as it was: right output, wrong counters) | 127 | 1,985,790,578 |
| p4 without the sink call (wrong output) | 121 | 1,975,981,598 |
| p4 without both | 72 | 1,295,758,727 |
| rg | 31 | 431 million |

The counter write costs about 45 ms because `bytesSearched` sits four structures deep (`RegexCache`, `Meta.Cache`,
`Hybrid.Regex.Cache`, `Hybrid.Cache`) and the chain is rebuilt for every line; the sink event (the `SinkMatch`,
`SummarySink.matched`, `DrainSink`'s take and write, their pairs and `Except`s) about 55 to 60 ms. Of the 72 ms left, about
10 are start-up and the read; the rest is the window `Input`, the read-only loop's two records (`Scan`, `FwdRO`),
`isImpossible` and `getPrefilter` each line, and the round. Session 453's floor (the read-only loop and one `memchr` a line,
in process) was 20 ms.

**6. What it means.**
- **PR-62's estimate for items 3a and 4 (30 to 45 ms for `one_every_line`) was wrong.** It set the floor prototype's
  in-process time beside a whole run and left out the counters and the sink event. Measured: about 173 ms, 5.5 times rg.
- **Inside today's `Api`s** (the matcher entered once a line, the sink called once a line) step 2 buys about 2.4 times on
  `one_every_line` and 2 times on `ctl_short_lines` and `one_count_dense`, 10% on four more cases: rule 4's 8% many times
  over, and an estimated 2.97 to 2.84 on the geometric mean of the 54 (seven cases moved by the factors above).
- **The two largest costs left are per line, not per byte**, and they go when the round holds its work across lines. The
  counters: decided read-only searches compose (each adds its length to `bytesSearched` and leaves `progress` at `none`;
  `afterSearch` is additive), so k decided searches and one write of the sum at the round's end is the cache k calls of
  `findFwdImp` leave: still A-62's equality, none of A-60's weakening, and PR-25's obligation (c) ("the cache at the stop")
  kept exactly. To prove: one lemma, by induction on k. The count: `SummarySink.matched` in count mode without statistics
  only adds one and answers `!quitEarly`, and `DrainSink` takes nothing; n events are one addition of n (a law of the concrete
  instance, as Phase 18 rule 1 allows). **What is measured of that, per case** (`diag/ceilings-other.txt`, `perf stat -r 5`;
  the ceilings run with wrong behaviour, so they bound a design, they are not one): `one_every_line` 72 ms against rg's 31
  (2.3 times; instructions 1.30 G against 0.43 G); `-c .` on `short_lines.txt` 12 ms against 3 (128 M against 40 M
  instructions); `-c e` (`Pre`: no counters, so only the sink is left out) 23 ms against 9 (269 M against 89 M);
  `-c -v e` none (the invert path was not prototyped: base 143, p4 125, rg 15). Nothing measured here reaches rg: the
  batched round's ceilings are 2.3 to 4 times rg, and the rest (start-up, and the per-line work finding 5 lists) is not
  measured. Session 453's 20 ms is an in-process floor of one loop, not a result.
- **Holding the matcher's cache across lines needs the matcher to keep a search across candidates**: that is PR-25's
  `scanCandidateLines` (a `Matcher` method with a default body; accepted in principle, A-35; "the user plans it", A-42), with the
  read-only search as `RegexMatcher`'s side of it. The count's batch is the summary sink's (PR-62 item 6 is step 4's). Neither
  is in step 2's brief, which says "the `Matcher` `Api` does not change". Hence Q-79.

**7. What carries over whatever the answer.** The read-only loops (in the resuming shape of finding 4) and their equality with
`findFwdImp` (finding 2's lemma is its core); `findCandidateLineWindow`'s `Pre` branch searched directly (p1: most of
`one_count_dense`'s gain), whose equality is a few lines (`Pre.search` is pure; the cache is untouched); the round with its
state as arguments and its fuel laid out as the two present loops' (a outer fuel for `matchByLineFast`'s `for` and an inner one
for `findByLineFast`'s), so that its equality with the present loop is P18.3b's control-flow induction with no matcher law;
the line located without `Option`s (p4); the invert loop done the same way (not prototyped). Not to carry over: an instance
body that writes the counters each line (p2 to p4's entry: finding 5 prices it at 45 ms).

**8. Not done, and why.** No task written (Q-79; and the read-only loop's shape changes, finding 4). The invert path not
prototyped. `findFwdImpROEnd` and the matcher-level entry not compared cache for cache. The round's equality not probed
(finding 7 says why it should be P18.3b's kind). No gate schedule: the load stayed between 2.4 and 6.8 all session; the
instruction counts stand in for it.

**Recommendation** (Q-79): B. The per-line design is a real gain, but part of what it builds (the counter-writing entry, the
per-line sink call) would be built, proved and replaced by the batched round, whose measured ceilings are lower: 72 against
about 173 ms on `one_every_line`, 12 against 23 on `-c .` short lines, 23 against 34 on `-c e` (finding 6). Neither design is
shown to reach rg: the batched round's ceilings are still 2.3 to 4 times rg. The pieces of finding 7 are the batched round's
first tasks either way.

### PR-64 What a line still allocates after P21.10: the line's end, the read-only search's result and its scan, measured; the one removal near the bar searches a line twice on a cache miss (2026-12-02, session 465, status: closed, option B, A-70: not planned, kept as the record)

Asked by the user (A-69), as the end of P21.8's planning for whatever does not become a task. Evidence (not a dependency):
the session's scratchpad, summarised in PROGRESS.md "Session 465"; the patches are the prototypes' text, not printed. Base:
the tree P21.9 kept, binary `2986edfbf6879925` (`.lake/p21/P21.9/B`). Instructions are `perf stat -e instructions:u`, three
runs, the mean; times are hyperfine medians of two rounds at a 1-minute load of 1.8 to 5 (estimates, not a gate).

**1. What a line allocates** (gdb on `lean_alloc_small_object_core`, every 97th call, on `ctl_short_lines`, 65,536 lines).
The base: 367,727 objects, five a line in the loop: the step's pair (24 bytes) and its `some` (16), both in `coreLines`;
`memchr`'s `some` (16, in `lineEndAt`); `FwdRO.done` (32, `fwdAfterRO`); `Scan` (32, `scanFwdFast`). The run record is
updated in place. After P21.10: 236,680, three a line (`memchr`'s `some`, `FwdRO.done`, `Scan`). With A, R, B, C and D (below)
stacked: 40,061, none a line. On `one_count_dense` (the `Pre` path, `preLines`) the base allocates more kinds: the step's
pair and `some`, the record rebuilt (64 bytes), `Choice.find`'s `Span` and its `some`, and the round's and the summary
sink's per-run objects; P21.10 removes the record's (1,641,710 objects to 1,450,094). The rest of the `Pre` path's
per-line objects (the step's pair and `some` in `preLines`, `Choice.find`'s `Span` and `some`) was not prototyped.

**2. The removals, each alone on the base** (instructions, the base's counts first):

| removal | `one_every_line` | `ctl_short_lines` | `one_count_dense` | `one_count_invert_dense` |
|---|---:|---:|---:|---:|
| base | 965,804,963 | 93,107,614 | 356,877,089 | 483,985,253 |
| A: the step called at one place in `coreLines` | 0.933 | 0.945 | 0.998 | 0.999 |
| R: `runStep`'s record updates out of line | 1.023 | 1.018 | 0.944 | 0.960 |
| A and R (P21.10) | 0.855 | 0.875 | 0.944 | 0.960 |
| B: the line's end eight bytes a step, in Lean | 0.976 | 0.982 | 1.004 | 1.001 |
| B-C: the line's end by a C `memchr` that returns no `Option` | 0.953 | 0.962 | 0.970 | 0.975 |
| C: `Scan` packed in a `UInt64` | 0.968 | 0.971 | 1.000 | 1.000 |
| D: `FwdRO.done` packed in a `UInt64` | 0.935 | 0.944 | 1.000 | 1.000 |
| A, R and D | 0.800 | 0.828 | 0.944 | 0.960 |
| A, R, C and D | 0.760 | 0.792 | 0.944 | 0.960 |

In time, against the base, on `one_every_line` (two readings each): A and R 0.865 and 0.880 (and 0.858, 0.870, 0.865,
0.899, 0.926 and 0.841 in three later rankings); D 0.923 and 0.959; C 0.932 and 0.968; B 0.981 and 1.038, and 1.063 and 1.074 on
`one_count_dense`, 1.075 and 1.065 on `one_count_invert_dense`; B-C 1.019 and 1.044. **On top of A and R**, D is 0.913, 0.863,
0.899 and 0.927 on `one_every_line` (0.936 in instructions), and 1.063 and 0.954 on `one_words_1k`; C on top of A, R and D is 0.937 and 0.930 (0.950 in instructions). Every
output equal. On all 57 cases in instructions: A and R raise none (geometric mean 0.993; no case above 1.000, and none but
the four above falls by more than 0.6%); D on top of them raises `one_words_1k` by 5.8% and `ctl_words_100_w` by 1.3%; C on top of D raises none.

**3. D, and why it is a proposal.** The text: a copy of the read-only loops, `fwdLoopROd` and `fwdAfterROd`, whose leaves
are `encDone r : UInt64` (`.done fin _ matAt` as `fin <<< 32 ||| matAt <<< 1 ||| 1`, every other result 0; the compiler
returns a `UInt64` unboxed). `coreLines` runs it first; on 0 it runs `fwdLoopRO` from the line's start, as now, for the
result that resumes the search (`.loop`, `.after` and `.restart` carry a state, a position and an `Option HalfMatch`, which do
not fit in the word). Where the lazy DFA misses its cache, the line is therefore searched twice up to the miss: that is
`one_words_1k`'s 5.8% (an eligible case, 119 ms in P21.9's table). Ways out, none tried: the miss's fields in a second word
held in the cache; after a miss, the rest of the batch on the present path. **Its proof, not written**: (1) `fwdLoopROd = encDone
∘ fwdLoopRO`, and the same for `fwdAfterROd`, by strong induction on `input.end - «at»` with both bodies (40 lines of port
text) unfolded branch by branch; (2) the decoding, a lemma about bits, which needs no bound on the search if `encDone`
tests that `fin` and `matAt` fit and answers 0 otherwise; (3) one branch of P21.5's `coreLines_eq_aux`, rewritten with (1)
and split on the result. No statement of P21.5 or P21.7 changes.

**4. C.** `scanFwdFastN` returns the scan's position and state in one `UInt64` (a position under 2^32, else the present
scan). Its proof: `scanFwdFastN` equal to `scanFwdFast`'s fields packed, by induction on `stop - pos`, and either a second
copy of `fwdLoopRO` that uses it, with its equality, or `fwdLoopRO` itself changed, which P21.4's resume lemmas
(`LeangrepProofs/RegexAutomata/Hybrid/SearchRO.lean`) unfold. It does not clear the bar on its own or on top of D.

**5. B and B-C.** B (`findByteWords`, `Lines.word8` and `Lines.zeroBytes` from P21.2) would need a lemma that it finds the
first terminator as `memchr` does, as P21.2's `countFromWords_eq` did for the count; it is slower on the `Pre` cases, so it
is dropped. B-C's Lean body would be `(memchr ..).getD ..`, so its proof is a few lines, but it is new C (Phase 18 rule 9
as A-59 amended it) and shows no gain in time; it is not proposed.

**Recommendation** (Q-82): B, close step 2 with P21.10. What D gives is on one case, two of its four readings there (0.913,
0.927) are at the bar or above it, and it needs its second search removed by a design not yet made; steps 3 and 4 hold the larger per-line costs of
PR-62.

### PR-65 Phase 21's step 3 measured: the iterator copies the buffer for every matched line; a fold proved equal to the iteration; a `Matcher` method for the rest (2026-12-03, session 468, status: accepted, Q-83 A and Q-84 A, A-73; F planned as PLAN.md P21.11, the rest for step 3's next planning session)

Asked by the user (A-72), as the end of step 3's planning for whatever does not become a task. Evidence (not a
dependency): `/home/semar/.cache/leangrep-baselines/phase21-step3-plan/` (`bin/` the binaries, `proto/` the prototypes'
patches, `prof/` the profiles, `all4.txt`, `q-R.txt` and `f2c.txt` the instruction tables). Base: `7e4c9cc` with the
collaborator's rename in `RabinKarp.lean`, binary `cbeb2850e8379b71` (P21.10's B). Instructions are `perf stat -e
instructions:u`, three runs, the mean; times are `perf stat`'s task clock or hyperfine medians at a 1-minute load of 1.7 to
9 (estimates, not a gate).

**1. The copy** (PLAN.md finding 22). `findIterAtInContext` (`Leangrep/Printer/Util.lean`) cuts the haystack at the line's
end with `bytes.extract 0 m.end` before it iterates; `Replacer.replaceAll` does the same. `extract` copies, from the
buffer's start: on `--count-matches e` that is 6.34 GB in 192,056 calls (33 KB a call, 400 times the 15.6 MB file), 99.6%
of the bytes the run copies (gdb on `lean_byte_array_copy_slice` and `lean_copy_sarray`). `memcpy` is 27 to 30% of the
samples there, 17% on `-c -o '[A-Z]\w+'` and on `-o -r '$1' '(f)n\b'`. Rust's `&buf[..end]` is free. The cut matters to
the search: for a regex with look-around, the copy's end is the end of input.

**2. A match's cost** (finding 23), the line search subtracted (`-c PAT` from `--count-matches PAT` or `-c -o PAT`):

| pattern | the search | base | RW (below) | rg |
|---|---|---:|---:|---:|
| `e` | `Pre` (`memchr`) | 4,019 | 1,493 | 319 |
| `[A-Z]\w+` | `Core`: the lazy DFA forward, then reverse | 15,748 | 12,413 | 1,298 |

rg counts on `one.txt`: 746,226 matches of `e` on 192,056 lines; 322,147 of `[A-Z]\w+`.

**3. The prototypes** (finding 24), each on the base:
- **F**: the iteration as a pure recursion with the state as its arguments (`foldIterGo`, `foldIterAtInContext`), called
  by the three sinks; the copy kept. No `Api` change. It is P21.11.
- **R**: F, and a `Matcher` method `foldMatchesTo` (with `findAtTo`) whose default is F's fold on the copy;
  `RegexMatcher` overrides it: for the `Pre` strategy, the prefilter's `find` called directly in a loop (with the
  `minimumLen` check of `isImpossible`); for the rest, `searchWith` on the cache's main half with one `Input` a match;
  the copy kept.
- **W**: no copy for a regex whose look set is empty: the search runs on the buffer with the line's end as the span's
  end (`Input.setRange`).
- **RW**: R and W.

| case | base instructions | F | W | R | RW |
|---|---:|---:|---:|---:|---:|
| `one_count_matches_dense` | 3,371,065,251 | 0.856 | 0.818 | 0.640 | **0.436** |
| `one_only_matching_dense` | 6,059,752,152 | 0.947 | 0.898 | 0.931 | **0.823** |
| `ml_dense_4m` | 1,537,635,485 | 0.938 | 1.007 | 0.805 | 0.804 |
| `ml_dense_1m` | 390,233,322 | 0.939 | | 0.807 | 0.807 |
| `json_invert_2m` | 1,207,850,284 | 0.939 | | | 0.842 |
| `one_dense_captures` | 764,193,050 | 0.979 | 1.050 | 0.973 | 0.973 |

In time (task clock, ms): `one_count_matches_dense` base 327, F 285 (in the planning schedule of P21.11, 328.0 to 275.0
on the medians, −16.16%), RW 122 (rg 29); `one_only_matching_dense` 542, F
502, RW 405 (rg 65); `ml_dense_4m` 105, RW 86 (rg 16). Over all 57 cases F's geometric mean is 0.991 and no case is above
1.005; R's and RW's 0.976 and 0.966, no case above 1.006 (both measured with the window on the JSON sink's path too, which
takes `json_invert_*` to 0.84: R's mean without it is somewhat higher). W alone raises `one_dense_captures` 5%: its text copies once a
match there (an artefact, gone in RW). Every output equal but the two `--json` cases (their elapsed time).

**4. What each costs in proof** (finding 25).
- **F: proved** (P21.11). `foldIterGo_eq`: `Matcher.findIterAt` run in `StateM σ`, its callback the `modifyGet` of a
  step, is `foldIterGo` on fuel `size + 2`; `foldIterAtInContext_eq` lifts it through the cut. Standard axioms. Run first
  natively before the proof: 760 comparisons, 0 differences.
- **R**: an `Api` change (the class `Matcher` gains a method with a default body), with `RegexMatcher`'s override proved
  equal to the default, the cache included, as P21.5's `scanCandidateLines` was (A-62's equality). On the copy the proof
  is unfolding: the same `Input`s, the same searches, `isImpossible` written out for the span. Not written.
- **W for the `Pre` strategy**: exact, the cache included (the prefilter does not touch the cache). Its proof needs a
  locality lemma: `Choice.find` on the buffer with the span `[at, end)` equals `Choice.find` on the buffer cut at `end`.
  P13.26's `find_exact` characterises `find` by `OccursIn`, under `hay.size < USize.size` and the Two-Way hypothesis for
  `memmem` (PR-17); the lemma follows from it on both haystacks, or by congruence on each searcher. Not written.
- **W for the `Core` strategy: not exact.** At the span's end the lazy DFA's last step reads `haystack[end]` where the copy
  reads the end of input, so it computes, and caches, another transition. For a regex with no look-around the matches
  are the same; the cache is not, so P21.5's and A-62's equality "the cache included" fails. `one_only_matching_dense`'s
  0.931 (R) to 0.823 (RW) is this piece.

**5. What is left after RW** (finding 26). The lazy DFA's path: 12,413 instructions a match; in the flat profile of
`-c -o '[A-Z]\w+'` about half the samples are allocation and freeing (`lean_alloc_small_object_core` 18%, `mi_free`
16%, `lean_dec_ref_cold` 10%). Who allocates (gdb on `lean_alloc_small_object_core`, every 997th call, six frames, on RW
and the first 1.5 MB of `one.txt`, 23,851 matches; the whole file's run did not finish under the session's load): 2.35 M
objects, 53% (about 52 a match) in the lazy DFA's search: `fwdAfter` 11.6% (about 11 a match, two for each of a match's 6.1
bytes: the `some (HalfMatch ..)` of PR-22 item 2), `trySearch` 7.2%, `findFwdImp` 6.2%, `revAfter` 4.9%, `fwdLoop` 4.7%,
`findRevImp` 3.5%, `fromInputReverse` 2.0%, `eoiFwd` 1.5%, `Match.new` 1.2%; `metaMatches` (the prototype's wrapper)
3.2%; determinization (the cache's filling, larger on a short prefix) 20%; the line search and the sink 10%; 17% in
sites below the 45 listed. It is the engine's cost a match, not the iterator's. The `Pre` path: `lean_dec_ref_cold` 17%, and two per-line costs of the summary sink:
`SinkMatch.lines` copies each matched line to count its lines (about 9.8 MB), and `trimLineTerminator` allocates a
one-byte array a line. `Lines.countRange` (P21.6) counts without the copy.

**How far each takes the cases** (the session's estimate, nothing binding): `one_count_matches_dense` RW 122 ms against
rg's 29, of which the line search is 31 (rg's 10: step 2's ground); `one_only_matching_dense` RW 405 against 65, most of
it item 5's engine cost; `ml_dense_4m` 86 against 16 (multi-line's loop, and `memmem`'s prefilter: NP-2);
`one_dense_captures` unmoved (the PikeVM's captures: NP-1). Nothing here reaches rg; RW takes the two iterator cases 2.6
and 1.3 times closer.

**Options.**
- **Q-83**: (A) the `Matcher` method of R, with W for the `Pre` strategy only (exact): one planning session prints it
  (the method, its default, the override and its equality, the locality lemma), then two or three tasks; measured
  0.436 on `one_count_matches_dense` and 0.805 on `ml_dense_4m`, 0.931 on `one_only_matching_dense`. (B) no: P21.11
  alone.
- **Q-84**: W for the `Core` strategy (0.931 to 0.823 on `one_only_matching_dense`). (A) an end of the haystack in
  `Input`, the twin of `haystackStart` (P12.8b's): exact, but `haystackStart` is in 26 files (11 of them proofs) and the
  proofs of the engines state facts about `haystack.size` (corrected by A-73; this said "266 places"); (B) weaken the cache obligation for this search to "the same matches" (A-60's kind of weakening; the lazy
  DFA's cache then differs by transitions after a line's end); (C) not now: the engine's own cost a match (item 5) is
  larger, and is the next thing to plan.

**Recommendation**: Q-83 A, Q-84 C; revised to Q-84 A after the user's question (A-42 had accepted it), built with the
engine's per-match work. **Answered** (A-73): Q-83 A, Q-84 A, as recommended.

### PR-66 Phase 21's step 3, second part: the end of `Input` and the engine's cost a match, surveyed; a step of its own (2026-12-03, session 470, status: planned in part in session 480 (A-79, PR-70): item (c) and the engine's cost on the copy printed as PLAN.md P21.17 and P21.18; the end of `Input` planned in part in session 483 (A-81, PR-71) as P21.19 and in session 485 (A-82, PR-72) as P21.20 and P21.21, and in session 488 (A-84, PR-73) as P21.22, its rest (the replacer's captures) a brief of step 5, Q-89 answered A (A-83); Q-88 answered A, A-80; A-74)

Asked by the user (A-74). A-73 decided (2): an end of the haystack in `Input`, the twin of `haystackStart`, planned with
the engine's per-match work (PR-65 item 5; PR-22 candidate 2, A-42), and left to this session whether it stays in step 3.
Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/phase21-step3b/`.

**1. What an end in `Input` touches in the port** (read in `f27a2c9`; `haystack.size` read as the end of input; found by
a grep for `haystack.size` in `Leangrep/RegexAutomata` and by reading, so a lower bound, not a checked count):
- the lazy DFA's end of input: `Hybrid/Search.lean` `eoiFwd` (`sp.end < hay.size`, then the byte after the span or
  `nextEoiState`) and the read-only loop's copy of it (P21.4, `if sp.end < hay.size`);
- the dense DFA's: `Dfa/Search.lean` `eoiFwd` (two reads);
- the reverse search's start: `Util/Start.lean` `fromInputReverse` (`input.haystack[input.end]?`, the byte after the
  span as the look-behind);
- the PikeVM: `Nfa/Thompson/PikeVM.lean` (the byte at `pos`, and every look through `LookMatcher.matches`, which takes
  `haystackStart` and would take the end too);
- look-around: `Util/Look.lean`, nine reads (`isEnd`, `isEndLF`, `isEndCRLF`, the four word-boundary tests and their
  half forms);
- `Meta/Strategy.lean` `isImpossible` (`input.end < input.haystack.size` for an always-anchored end);
- `Util/Search.lean` `setSpan`'s check and `setRange`'s default end;
- the prefilters take the haystack and the span (`Choice.find`): an end in `Input` does **not** make memmem, Rabin-Karp
  or Aho-Corasick read only below it. Their locality (a congruence over each one's loop, as P21.12's `findByte_cut` is
  for `memchr`) is part of (2)'s proof cost either way.

**2. What it touches in the proofs.** `haystackStart` appears 247 times in eleven proof files (`Util/Determinize.lean` 82,
`Hybrid/Dfa.lean` 70, `Nfa/Thompson/PikeVM.lean` 51, `GrepRegex/Matcher.lean` 12, `Meta/Regex.lean` 9,
`Hybrid/Search.lean` 8, `Meta/Strategy.lean` 5, `Hybrid/SearchRO.lean` 5, `Nfa/Thompson/Nfa.lean` 4,
`RegexSyntax/Hir.lean` 2, `GrepRegex/ScanLines.lean` 1), `haystack.size` 121 times in nine (119 of them in the eight
under `LeangrepProofs/RegexAutomata`, A-73's count). The HIR's semantics,
`Matches lm hay start hir s e`, takes the window's start; an end needs either an end in `Matches` (every primary spec of
the engines restated) or, likely cheaper, one locality lemma of the semantics (`Matches` on the buffer with an end is
`Matches` on the cut) and each engine proved equal to itself on the cut. Which of the two is the planning session's first
design question.

**3. The engine's cost a match** (PR-65 item 5, on the first 1.5 MB, not re-measured): about 52 objects a match on the
lazy DFA's path, 53% of the objects: `fwdAfter`'s `some (HalfMatch ..)` for every byte read in a match state (PR-22 item
2), `trySearch`, `findFwdImp`, `revAfter`, `fwdLoop`, `findRevImp`, `fromInputReverse`, `eoiFwd`, `Match.new`. The search
loops these touch are the ones an end in `Input` changes (`eoiFwd`, `fromInputReverse`), which is A-73's reason to plan
them together.

**4. Not done here: the prototype** A-73 asked for (the per-match allocations with the end in `Input`, timed on
`one_only_matching_dense` and `one_dense_captures`). The session spent itself on P21.12 and its proofs. It is the next
planning session's first item.

**5. Where it leaves the cases** (estimates, nothing binding): after P21.12, `one_count_matches_dense` is about 0.55 of
P21.11's instructions (P21.11's schedule: 268 ms, rg 30), of which the line search is about 31 ms (rg 10, step 2's
ground); `one_only_matching_dense` (502 ms, rg 66), `one_dense_captures` (94, rg 11) and `ml_dense_4m` are this
proposal's: the lazy DFA's and the PikeVM's cost a match, and the copy for look-around and memmem.

**Recommendation.** A step of its own after step 3 ("step 3b", or step 5), planned by a session of its own, whose first
items are, in order: (a) the prototype of section 4 on the lazy DFA alone (the `HalfMatch` option of `fwdAfter`, the
end in `Input` read by `eoiFwd` and `fromInputReverse`), timed on `one_only_matching_dense`; (b) the semantics question of
section 2, as a run-first statement on the patterns of `Tests/RegexSpec.lean`; (c) the three prefilters' locality.
Nothing here needs the user's answer before that session; the step's `Api` (the field of `Input`) is A-73's.

### PR-67 PR-62 item 8 probed: the skip scan by words, by `memchr` and with a second offset; none reaches rg's order (2026-12-04, session 476, status: answered, Q-86 B, A-77: Teddy in C, a probe first)

Asked by the user (A-76: "Item 8 only"). The brief (PLAN.md Phase 21, "Beside the steps") asked first for a probe of the
whole search, candidates verified, on the cases that run the Rabin-Karp skip scan, and said: if it reaches rg's order a step
is planned from it; if not, the question of SIMD goes to the user. **No file under `CODE/`, `PROOF/` or `Tests/` changed.**
Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/session476-rk/` (`Dump.lean`, `Probe.lean`,
`probe.patch`, `instr.txt`, `bench.{A,B}.{1,2}.txt`, `instr.sh`, `run.sh`).

**The criterion, fixed before measuring.** "rg's order": every eligible case (median at least 30 ms) within 1.5 times rg. A
middle outcome: at least 25% faster than now on two eligible cases, short of that. Either of the two misses goes to the user.

**1. The needle sets** (`Dump.lean`: each case's matcher built as the CLI builds it, `one.txt`, 15,593,146 bytes). Eight
cases, five sets:

| Set (cases) | Needles | `hashLen` | Bytes at `k` | Candidates at `k` | With the best second offset |
|---|---:|---:|---:|---:|---:|
| `-i Utf8Sequences` (`one_literal_casei`, `tree_literal_casei`) | 8 | 4 | 1 (`8`) | 74,749 (0.5%) | 2,257 |
| the four alternates (`one_alternate`, `tree_alternates`) | 4 | 9 | 4 | 159,681 (1.0%) | 3,822 |
| the same under `-i` (`one_alternate_casei`, `tree_alternates_casei`) | 34 | 3 | 9 | 1,225,070 (7.9%) | 224,404 |
| `-i -e fn -e fo -e fi` (`one_needles_dense`) | 12 | 2 | 2 | 216,704 (1.4%) | 54,470 |
| 60 `e`s, 60 spaces (`one_needles_long`) | 2 | 60 | 2 | 4,062,077 (26%) | 1,083,951 |

**2. In process** (`Probe.lean`, every match, best of seven): only the one-byte set gains much: `findAtSkip` 6.9 ms, the
scan by libc `memchr` 2.1, with a second offset 1.6. Eight bytes a step (any of two to four bytes, the test of PR-62's
prototype 2) gains 1.5 ms on the four alternates (7.5 to 6.0) and nothing on the rest; with nine bytes or dense candidates
it is slower. The cost that is left is per candidate (the call, the second test, the verification), not per byte.

**3. The whole search** (`probe.patch` on `ae7d935`: `Skip` gains `one`, the set's byte when it has one, scanned by
`Memchr.memchr`, and `two`, a second offset chosen by `offsetCost` without the haystack, tested before `candidate`; the
proofs not updated; switches by environment, so one binary is A, both off, and B, both on). Every count agrees with rg's.
Instructions (`perf stat`, user space, five runs; M):

| Case | rg | A (now) | `memchr` only | second offset only | B (both) |
|---|---:|---:|---:|---:|---:|
| `one_literal_casei` | 25.1 | 169.8 | 88.9 | 156.3 | 75.5 |
| `tree_literal_casei` | 51.2 | 309.0 | 227.9 | 295.6 | 214.4 |
| `one_alternate` | 26.5 | 184.7 | 184.7 | 164.5 | 164.5 |
| `tree_alternates` | 48.7 | 286.8 | 286.8 | 266.5 | 266.5 |
| `one_alternate_casei` | 64.8 | 526.2 | 526.2 | 360.6 | 360.6 |
| `tree_alternates_casei` | 87.2 | 631.7 | 631.7 | 464.6 | 464.6 |
| `one_needles_dense` | 58.7 | 580.7 | 580.7 | 561.6 | 561.6 |
| `one_needles_long` | 97.3 | 1059.0 | 1059.0 | 835.9 | 835.9 |

Time (`scripts/bench.sh -n 9` through a wrapper for A and for B, schedule A, B, A, B, 18 samples a binary a case; medians, ms;
survey quality: the 1-minute load was 3 to 6, from other work on the machine):

| Case | rg | A | B | B ÷ A | A ÷ rg | B ÷ rg |
|---|---:|---:|---:|---:|---:|---:|
| `tree_literal_casei` | 18.0 | 50.2 | 45.3 | 0.903 | 2.79 | 2.52 |
| `tree_alternates` | 17.2 | 47.4 | 46.8 | 0.988 | 2.76 | 2.72 |
| `tree_alternates_casei` | 21.3 | 76.9 | 66.6 | 0.866 | 3.61 | 3.13 |
| `one_literal_casei` | 8.4 | 21.1 | 17.1 | 0.808 | 2.51 | 2.03 |
| `one_alternate` | 8.3 | 20.7 | 20.2 | 0.976 | 2.50 | 2.44 |
| `one_alternate_casei` | 12.0 | 46.3 | 38.3 | 0.828 | 3.85 | 3.19 |
| `one_needles_dense` | 12.3 | 60.2 | 57.2 | 0.951 | 4.90 | 4.66 |
| `one_needles_long` | 15.6 | 73.0 | 61.9 | 0.849 | 4.66 | 3.96 |

**Reading.** Neither bar is met: B leaves every case 2.0 to 4.7 times rg, and its best eligible gains are 17.2%
(`one_alternate_casei`) and 15.1% (`one_needles_long`). Four eligible cases clear Phase 18's 8% bar (`tree_literal_casei`,
`tree_alternates_casei`, `one_alternate_casei`, `one_needles_long`). What is left is not the scan: the tree cases carry the
per-file cost (`tree_literal`, with no skip scan, is 166 M instructions against rg's 38 M: PR-62 item 9), and on `one.txt` B
leaves 53 M instructions above the floor of a run that only reads (`one_miss`, 22.6 M) where rg spends 13 M above its own.
rg's Teddy tests a fingerprint of three bytes for 16 or 32 positions at once, so its candidates are few; a scalar scan
either tests one offset (many candidates) or pays per candidate for the second.

**Options** (Q-86):
- **(A) The pure-Lean step, as probed.** Two changes to `RabinKarp.lean`, each proved so that `findAtSkip_eq` keeps its
  statement: the one-byte set scanned by `Memchr.memchr` (equal to `scanSet` when the set has one byte; `memchr`'s Lean
  body is its specification, A-26) and the second offset (a needle at `pos` has its own byte at `k2`, as the existing proof
  argues for `k`). Expected: the B column, 5% to 19% on six cases (four eligible ones by more than 8%); no case reaches rg.
- **(B) SIMD for the needle sets** (Phase 18 rule 9 amended): a Teddy in C behind an `@[extern]` with a Lean body, as
  `Memchr.memchr` is (A-26), proved by the same route (the Lean body is the specification). The only option measured
  elsewhere to reach rg on these cases (rg itself); its cost is a C port of Teddy (`aho-corasick-1.1.4/src/packed/teddy/`)
  and a differential suite for it. Not probed.
- **(C) Neither now**: item 8 stays a brief with this proposal as its record.

### PR-68 PR-62 item 8, the Teddy probe (A-77): a C Teddy wired in place of the skip scan; the middle bar met, rg's order not (2026-12-04, session 477, status: accepted, Q-87 A, A-78: the Teddy step, for its planning session; planned in session 478 as PLAN.md P21.16, PR-69)

Asked by the user (A-77: "B: allow SIMD (Teddy in C)", a probe first). **No file under `CODE/`, `PROOF/`, `SPEC/`, `Tests/` or
`c/` changed**; the probe ran in a detached scratch worktree (`leangrep-s477teddy`, removed). Evidence (not a dependency):
`/home/semar/.cache/leangrep-baselines/session477-teddy/` (`teddy.c`, `glue.c`, `harness.c`, `Needles.lean`, `needles.txt`,
`probe.patch`, `criterion.txt`, `instr.sh`, `instr2.txt`, `instr3.txt`, `instr-real.txt`, `run.sh`, `run2.sh`,
`bench.{A,B,C}.{1,2}.txt`, `bench2.{A,D}.{1,2}.txt`, `load.txt`, `load2.txt`, `medians.py`, `medians2.py`, `medians.txt`,
`medians2.txt`, `difftest.{B,C,D}.txt`).

**The criterion, fixed before timing** (`criterion.txt`, as PR-67's): eligible is a median of A (today) of at least 30 ms;
"rg's order" is every eligible case within 1.5 times rg; the middle outcome is at least 25% faster than A on two eligible
cases. Anything short of rg's order goes to the user. Slim 256-bit timed beside slim 128-bit; fat Teddy only if the scan
still dominated the 34-needle set after slim. It did (62% of B's profile), so fat was added (section 5).

**1. The C Teddy** (`teddy.c`, about 300 lines): Rust's `Slim<V, BYTES>` for `BYTES` 1 to 4 (`mask_len = min(4, shortest
needle)`), `Teddy<8>` (`Teddy::new`'s bucket assignment by the low nybbles of the first `mask_len` bytes, `7 - id % 8` for a
new key; `verify64`, `verify_bucket`) and `SlimMaskBuilder`, for 128-bit (SSSE3) and 256-bit (AVX2) vectors, and Rust's
`Fat<V, BYTES>` (`Teddy<16>`, `FatMaskBuilder`, 16 buckets in a 256-bit vector, 16 bytes a step), each behind
`__attribute__((target))`; a scalar scan below Teddy's minimum span (`16 + mask_len - 1`, or 32 for 256-bit), where Rust
falls back to Rabin-Karp (`api.rs:537`). Its answer is `findAt`'s: the least position, then the least ID (needles that match
at one position share their first `mask_len` bytes, hence a bucket, in ID order; Rust's comment in `Teddy::new` says this
is needed for correctness). The searcher is a flat blob built once (`teddy_build`). Verification compares inline: through
libc's `memcmp` it was a third of `one_alternate_casei`'s instructions.
- **Checked against brute force** (`harness.c`, before any timing): 22,656,295 random checks (alphabets with case pairs, 1 to
  64 needles, needles that are prefixes of others up to 63 IDs apart, every span length 0 to 40, `stop` inside the haystack)
  over five widths (scalar, slim 128, slim 256, fat, rg's choice), 0 mismatches; and every match of a find-iteration over `one.txt` for the five needle sets of
  PR-67 (dumped again by `Needles.lean`), 0 mismatches.

**2. Wired into leangrep** (`probe.patch` on `b020f95`): `Skip` gains `teddy : ByteArray` (the blob, empty when the switch
`TEDDY` is unset or 0; `TEDDY=1` slim 128-bit, `2` slim 256-bit, `3` fat, `4` rg's choice on this machine: fat above 32
needles, else slim 256-bit, as `builder.rs` chooses with AVX2), built in `Skip.new` by an `@[extern]`; `Choice.find` calls
`teddyFind` (an `@[extern]` whose Lean body is `findAt`) when the blob is not empty, else `findAtSkip` as today;
`c/leangrep_teddy.c` with a `lakefile.lean` target like `leangrep_memchr`'s. One binary is A, B, C and D:
`b6ede611010299cd` (slim only) for section 4, `4c0c81105a9547ac` (with fat) for sections 3 and 5. With the switch off it is
today's binary to 0.1% (instructions of `17e566b21f90b817`, the binary of `main`: `instr-real.txt`). `scripts/difftest.sh` on
B, C and D: `difftest-selftest: 26 passed, 0 failed`, `difftest: 2903 passed, 0 failed`.

**3. Instructions** (`instr.sh`, `instr3.txt`: `perf stat`, user space, five runs, M; every output agrees with rg's; D is
rg's choice: fat for the 34 needles of the `-i` alternates, slim 256-bit for the rest):

| Case | rg | A (today) | B (slim 128) | C (slim 256) | D (rg's choice) | D ÷ A |
|---|---:|---:|---:|---:|---:|---:|
| `one_literal_casei` | 25.1 | 183.4 | 103.1 | 74.9 | 74.9 | 0.408 |
| `tree_literal_casei` | 51.1 | 322.8 | 242.2 | 213.9 | 213.8 | 0.662 |
| `one_alternate` | 26.6 | 196.1 | 102.9 | 74.7 | 74.7 | 0.381 |
| `tree_alternates` | 48.6 | 298.2 | 204.7 | 176.4 | 176.4 | 0.592 |
| `one_alternate_casei` | 64.8 | 511.6 | 333.5 | 313.3 | 162.8 | 0.318 |
| `tree_alternates_casei` | 87.2 | 616.9 | 437.1 | 416.9 | 265.5 | 0.430 |
| `one_needles_dense` | 58.7 | 590.2 | 467.9 | 451.5 | 451.3 | 0.765 |
| `one_needles_long` | 97.3 | 969.3 | 125.1 | 97.9 | 97.9 | 0.101 |
| control `tree_literal` | 37.4 | 161.3 | 161.3 | 161.3 | 161.3 | 1 |
| control `one_miss` | 11.5 | 22.4 | 22.4 | 22.4 | 22.4 | 1 |

**4. Time** (`scripts/bench.sh -n 9` through `A.sh`, `B.sh`, `C.sh`, schedule A, B, C, A, B, C: 18 samples a binary a case,
rg 54; medians, ms; survey quality: the 1-minute load was 3.7 to 4.9, from other work on the machine):

| Case | rg | A | B | C | B ÷ A | C ÷ A | A ÷ rg | B ÷ rg | C ÷ rg | eligible |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `tree_literal_casei` | 18.1 | 54.0 | 46.7 | 45.9 | 0.864 | 0.850 | 2.99 | 2.58 | 2.54 | yes |
| `tree_alternates` | 17.9 | 50.2 | 43.5 | 42.9 | 0.867 | 0.854 | 2.81 | 2.44 | 2.40 | yes |
| `tree_alternates_casei` | 21.8 | 74.7 | 60.8 | 60.4 | 0.813 | 0.808 | 3.43 | 2.79 | 2.77 | yes |
| `one_alternate_casei` | 12.0 | 46.0 | 31.1 | 31.1 | 0.676 | 0.676 | 3.83 | 2.59 | 2.59 | yes |
| `one_needles_dense` | 12.6 | 59.6 | 50.5 | 51.1 | 0.847 | 0.857 | 4.74 | 4.02 | 4.07 | yes |
| `one_needles_long` | 15.4 | 70.2 | 19.5 | 19.8 | 0.278 | 0.282 | 4.56 | 1.27 | 1.28 | yes |
| `one_literal_casei` | 8.5 | 22.2 | 17.5 | 16.2 | 0.787 | 0.729 | 2.62 | 2.06 | 1.91 | no |
| `one_alternate` | 8.5 | 22.7 | 16.0 | 14.5 | 0.707 | 0.642 | 2.66 | 1.88 | 1.71 | no |
| control `tree_literal` | 16.8 | 42.4 | 42.1 | 40.3 | 0.992 | 0.949 | 2.52 | 2.50 | 2.39 | (control) |
| control `one_miss` | 7.1 | 11.6 | 11.6 | 11.5 | 1.000 | 0.986 | 1.64 | 1.64 | 1.62 | (control) |

**5. Fat Teddy, then rg's choice timed** (`scripts/bench.sh -n 9` through `A.sh` and `D.sh`, schedule A, D, A, D: 18 samples a
binary a case, rg 36; medians, ms; the 1-minute load 2.5 to 3.5). Slim puts all 34 needles of the `-i` alternates into one
bucket: their five keys (low nybbles of the first three bytes) first appear at IDs 0, 8, 16, 24 and 32, and `7 - id % 8` is 7
for each; every candidate verifies against all 34. Fat's `15 - id % 16` splits them 18 and 16, and its 16-byte step filters
each half by its own masks. In process, the iteration over `one.txt` falls from 13.0 to 4.1 ms.

| Case | rg | A | D | D ÷ A | A ÷ rg | D ÷ rg | eligible |
|---|---:|---:|---:|---:|---:|---:|---|
| `tree_literal_casei` | 17.2 | 51.6 | 43.5 | 0.844 | 3.00 | 2.53 | yes |
| `tree_alternates` | 17.6 | 48.3 | 40.7 | 0.842 | 2.75 | 2.31 | yes |
| `tree_alternates_casei` | 20.5 | 73.0 | 49.8 | 0.681 | 3.56 | 2.43 | yes |
| `one_alternate_casei` | 11.7 | 44.3 | 21.8 | 0.491 | 3.78 | 1.86 | yes |
| `one_needles_dense` | 12.4 | 58.8 | 49.4 | 0.839 | 4.73 | 3.97 | yes |
| `one_needles_long` | 15.2 | 67.4 | 18.9 | 0.280 | 4.43 | 1.24 | yes |
| `one_literal_casei` | 8.4 | 22.4 | 16.0 | 0.714 | 2.66 | 1.90 | no |
| `one_alternate` | 8.4 | 22.3 | 14.6 | 0.653 | 2.65 | 1.73 | no |
| control `tree_literal` | 16.1 | 41.2 | 41.5 | 1.006 | 2.55 | 2.57 | (control) |
| control `one_miss` | 7.0 | 11.6 | 11.8 | 1.015 | 1.65 | 1.68 | (control) |

**Reading.** **The middle outcome is met** (slim 128: `one_needles_long` 0.278, `one_alternate_casei` 0.676; rg's choice:
0.280 and 0.491, and `tree_alternates_casei` 0.681); **rg's order is not**: only `one_needles_long` is within 1.5 times rg
(1.24 with D); with D the other five eligible cases stay 1.86 to 3.97 times rg. Every eligible case gains more than PR-67's
best pure-Lean variant did (B 13.3% to 72.2%, D 15.6% to 72.0%, against 1.2% to 17.2%), and all six clear Phase 18's 8% bar.
Slim 256-bit adds little in time over slim 128 (the non-eligible `one_*` cases 6% to 9%; none on the eligible ones); fat
is what moves the `-i` alternates. What keeps the rest from rg is no longer the scan:
- **The tree cases carry the per-file cost**: `tree_literal`, with no skip scan, is 42.4 ms against rg's 16.8 (161 M
  instructions against 37 M) and does not move; no searcher can bring `tree_*` within 1.5 times rg alone (PR-62 item 9).
- **`one_needles_dense`**: Teddy is 8% of B's profile; the rest is the work of each of its 54,470 matched lines in Lean
  (allocation and reference counts, the round, `candidateLine`).
- **`one_alternate_casei`**: with slim, Teddy is 62% of B's profile (179 K candidates for 25,681 matches, all in one bucket:
  section 5), and `-n`'s line count 13% (`Lines.countRange`). Fat halves its instructions (333 to 163 M; rg 65) and leaves it
  1.86 times rg.
- **Start-up under `-i`** (`one_literal_casei`: B 103 M, of which the scan is about 34 M; the case-folding table's decode is
  the "Start-up under `-i`" brief).
- PR-67's `memchr` half (one-byte sets) is not needed: Teddy covers every set of 2 to 64 needles PR-67 found it for.

**What a step would be** (for the planning session, if planned; not printed here):
- **Which searcher**: rg's choice (`builder.rs`) on x86-64: fat (AVX2) above 32 needles, slim 256-bit with AVX2, slim
  128-bit with SSSE3 only, the scalar scan otherwise; chosen once, when the searcher is built.
- **Module** `Leangrep/AhoCorasick/Packed/Teddy.lean` (pure core): a `Teddy` structure holding the `RabinKarp`, the blob
  built **in Lean** from the needles (masks and buckets, a few dozen lines; the probe built it in C) and a proof that the
  blob is the builder's, so that the C `find` can only see a consistent blob; `Teddy.find : Teddy → ByteArray → Nat → Nat
  → Option Match` as `@[extern "leangrep_teddy_find"]` with the Lean body `t.rk.findAt hay pos stop`. `Choice.find`'s
  `.rabinKarp rk (some s)` branch calls it; one proof in `LeangrepProofs/RegexAutomata/Util/Prefilter.lean` (the line that
  rewrites by `findAtSkip_eq`) is repaired, no theorem's statement changes. `findAtSkip` and its proof stay (the Lean body
  could be either it or `findAt`; equal by `findAtSkip_eq`).
- **C** `c/leangrep_teddy.c`: the probe's `teddy.c` without the builder, dispatched once by `__builtin_cpu_supports`
  ("avx2", "ssse3"), with the scalar scan as the fallback and the only path where `__x86_64__` is not defined (VeriLib
  also builds macOS and Windows releases, `veriapps-build.toml`). A `lakefile.lean` target and `extern_lib` like
  `leangrep_memchr`'s.
- **Lint**: the `@[extern]` fence gains `Leangrep/AhoCorasick/Packed/Teddy.lean`; CLAUDE.md's C paragraph names the third
  C file.
- **Tests**: a suite `teddy` comparing the compiled `Teddy.find` with `findAt` (the Lean body run directly) as suite
  `memchr` does, on random needle sets and haystacks (the harness's generator, ported) and on the corpus; difftest as today.
- **Not changed**: `isFast` stays false for the packed searcher (rg's Teddy is fast for needles of three bytes or more;
  changing it changes which literals grep-regex extracts: D-013, a question of its own).

**Options** (Q-87):
- **(A) Plan the Teddy step as probed** (slim 128 and 256 and fat, rg's choice among them at run time, the design above):
  expected the D column of section 5, 15.6% to 72.0% on the six eligible cases and 28.6% to 34.7% on the two below 30 ms; no
  case but `one_needles_long` reaches rg's order.
- **(B) (A), and plan next what keeps the rest from rg**: PR-62 item 9 (system calls per file, for the tree cases), the
  "Start-up under `-i`" brief, and the per-match cost of `one_needles_dense` (PR-66 item 3); each needs its own probe first.
- **(C) Neither now**: item 8 stays a brief with PR-67 and this proposal as its record.

### PR-69 The Teddy step as planned (P21.16): where it departs from PR-68's sketch (2026-12-04, session 478, status: planned, A-78; PLAN.md P21.16)

Session 478 wrote the step PR-68's "What a step would be" sketched (A-78) and built it in a scratch worktree. Five
points depart from the sketch; none changes what A-77 allows (C behind `@[extern]` with a Lean body, differential tests,
no theorem of `LeangrepProofs` broken), and none changes a theorem, an `Api.lean`, a decision or a scope tier.

1. **Two Lean modules, not one.** `Skip` must hold the searcher: the theorem `Choice.new_eq_rabinKarp` (and the private
   `rabinKarpNew_eq` under it) fixes the choice as `.rabinKarp rk skip` with `skip = Skip.new rk` (`skip : Option Skip`), so
   neither a new `Choice` constructor (every proof that cases on `Choice` would gain an arm) nor a new type for `skip`
   (its statement would change) is free. `Skip` is in `Packed/RabinKarp.lean`, and `Teddy.find`'s body needs
   `findAtSkip` from the same file: one module would be an import cycle. So `Packed/Teddy/Builder.lean` (Rust's
   `teddy/builder.rs` and the building half of `generic.rs`; imported by `RabinKarp.lean`) holds the blob, its builder
   and the structure `Teddy`, and `Packed/Teddy.lean` (imported by `Util/Prefilter.lean`) holds the `@[extern]`. Lint's
   fence names only `Packed/Teddy.lean`.
2. **The structure ties the blob to its needles, not to the `RabinKarp`.** `Teddy` is `{patterns, blob, h : blob =
   Teddy.build patterns}`, and the C reads the needles from `t.patterns`, so every blob the C sees is the builder's for
   the needles it reads (no out-of-range ID whatever the caller passes). `Skip.new rk` sets `teddy := .new rk.patterns`.
3. **The Lean body is `findAtSkip`, not `findAt`.** `Teddy.find t rk s hay pos stop := rk.findAtSkip s hay pos stop`,
   so `Choice.find`'s new branch (`Teddy.find s.teddy rk s ...`) unfolds to the old one: no proof changes (`git diff` of
   `PROOF/` empty, as P13.12 kept it). The C answers `findAt`; the two are equal for every table `Skip.new` builds
   (`findAtSkip_eq`), and `Choice.new` holds no other (`Choice.new_eq_rabinKarp`). A body of `findAt` would need two
   proof repairs (`Choice.find_rabinKarp_eq_some_iff`, the `findAtSkip_le` step of `Hybrid/Dfa.lean`) for the same
   binary.
4. **The builder avoids `Classical.choice`.** Keyed by `List UInt8` (the first form), `Teddy::new`'s bucket map made
   `Teddy.build` depend on `Classical.choice`; through `Skip`'s type that reached `set_of_occurs`, whose axiom guard
   (`[propext, Quot.sound]`) failed. Keyed by a `Nat` (the low nybbles as base-16 digits), `Teddy.build` depends on
   `[propext, Quot.sound]` and every guard holds unchanged.
5. **A second entry, `Teddy.findWith w`**, with the same Lean body and the searcher forced (the scalar scan, slim 128,
   slim 256, fat), so suite `teddy` tests each searcher on any machine that has it; nothing else calls it.

Also: below Teddy's minimum span, for `maskLen` 1 with more than 16 needles (where `builder.rs` declines Teddy), without
SSSE3 and off x86-64, the C scans with the slim masks (a scalar Teddy: each position's first `maskLen` bytes through the
masks, then the buckets that pass), not by brute force as the probe did; Rust falls back to Rabin-Karp there. The macOS
arm64 release (`veriapps-build.toml`) compiles only that path (checked with `clang --target=aarch64-linux-gnu`),
so there it replaces the Lean skip scan everywhere; **its speed is not measured** (every timing here is x86-64 with AVX2,
and the gate cannot see it; suite `teddy` checks its answers through `findWith 0`). `veriapps-build.toml` builds
linux/amd64 and macOS arm64 only, not Windows (its header: the OS shim is POSIX), though the brief and PR-68
named Windows too.
And the gate script of Phase 19 (`P19-gate`, reused by Phase 21 as `.lake/p21/gate.sh`) still named `scripts/bench.sh`
and `scripts/mean-table.py` from the repository root after the layout move; its three lines now name `SRC/scripts/`
(PLAN.md "The gate script" under Phase 19), and P21.16 extracts it again.


### PR-70 PR-66 planned: the prefilters on the buffer and the lazy DFA's cost a match on the copy printed; the end of `Input` measured and checked, its semantics a question (2026-12-05, session 480, status: planned, A-79; PLAN.md P21.17 and P21.18, step 5's brief; Q-88, answered A: A-80; the end of `Input` planned in part in session 483: P21.19, A-81, PR-71; in session 485: P21.20 and P21.21, A-82, PR-72; and in session 488: P21.22, A-84, PR-73)

Asked by the user (A-79). Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/session480-pr66/` (`bin/` the
binaries, `proto/` the prototypes' patches, `instr*.txt` and `all57.txt` the instruction tables, `runfirst/` the
congruence check, `stmt/` the statement, `P21.17.patch`, `P21.18-on17.patch` (P21.18 as printed, over P21.17) and `combined.patch`; `e2e/` the end-to-end check). Base: `71892d5` with the collaborator's
rename in `RabinKarp.lean`, binary `e1b1128446e3c130` (P21.16's B). Instructions are `perf stat -e instructions:u`, five
runs (three for the 57 cases), the mean; every output was compared with rg's and none differs.

**1. The pieces, measured one by one** (PR-66 section 4; instructions ÷ the base):

| piece | `json_invert_8m` | `json_invert_2m` | `one_only_matching_dense` | `one_dense_captures` | `one_only_matching` |
|---|---:|---:|---:|---:|---:|
| pre: memmem, Rabin-Karp (Teddy's body) and Aho-Corasick search the buffer (no copy) | 0.803 | 0.816 | 1.000 | 1.000 | 1.000 |
| H: `findFwd` runs `findFwdImpFast` (no `some (HalfMatch ..)` a byte in a match state) | 1.000 | 1.000 | 0.929 | 0.983 | 0.994 |
| H and D on the copy: the `Core` override holds the lazy DFA's cache across a line's matches | 1.000 | | 0.883 | 0.970 | |
| pre and E: an end in `Input` read by the lazy DFA; the `Core` override searches the buffer to it | 0.803 | 0.816 | 0.892 | 0.953 | 0.981 |
| pre, E and H | 0.803 | | 0.821 | 0.936 | |
| pre, E, H and D | 0.803 | 0.816 | 0.775 | 0.923 | 0.971 |

Over the 57 cases (pre, H, pre-and-E, pre-E-H-D) no case rises above 1.007 (`one_every_line`, `ctl_short_lines`: E's
extra field) and none falls but these. **`ml_dense_4m` and `one_count_matches_dense` do not move** (1.000 to 1.003; 0.998):
the first is the multi-line loop and memmem's own speed (`-U -c` asks for no match positions, so no copy is made), the
second already searches the buffer (P21.12). In time (quick A, B, B, A pairs of `perf stat -r 10`, task clock, a 1-minute
load of 1.3 to 4: estimates): H alone takes `one_only_matching_dense` from about 486 to 455 ms (−6.4%, under the 8% bar);
H and D on the copy from about 481 to 424 ms (−11.9%).

**2. Where the copy and the cost are** (flat profile of pre-E-H, `one_only_matching_dense`): allocation and freeing are
still 43% of the samples (`lean_alloc_small_object_core` 16%, `mi_free` 13%, `lean_dec_ref_cold` 9%), the scan 10%;
what is left is the lazy DFA's search in `LazyM` (a `FwdRO` and an `Except` a search, the reverse search's `some
(HalfMatch ..)`, the `Match` and the tuples), the engine's cost a match proper: 4,453 M instructions against rg's 679 M.
The replacer's copy (`Replacer.replaceAll`, `one_dense_captures`) needs a search of captures up to an end (`capturesAt`
has no end): a search on the buffer without one ran past the line and cost 22% more (an unsound probe, discarded), so
that piece is not measured.

**3. The semantics question (PR-66 section 2): decided by a run-first check, with a question.** The end was extended,
in a prototype, to every place that reads past a span's end: the lazy DFA's `eoiFwd` and `fwdFinishRO`, the reverse
start's look-behind byte (`Start.Config.fromInputReverse`), `RegexInfo.isImpossible`, `Input.isCharBoundary` (for
`Util.Empty`'s split check), and the PikeVM: its byte transitions at `pos` (`ByteRange.matchesAt`, `sparseMatchesAt`) and
its look-around (`LookMatcher.matches`, given the cut in the check). Then `Meta.Regex`'s four searches (`searchWith`,
`searchHalfWith`, `searchSlotsWith`, `isMatchWith`) on the buffer with the end were compared with the same searches on
the copy cut at the end, two caches threaded through every span of each buffer, every cache field compared (the lazy
DFA's tables, starts, counters and progress; the PikeVM's stack, sets and slot tables; the captures): 61 patterns (`$`,
`(?m)$`, `\z`, CRLF `(?mR)$`, `\b`, `\B`, `\b{end-half}`, ASCII and Unicode word looks, empty matches, multi-byte needles,
Unicode classes) on 14 buffers (CRLF, non-ASCII, invalid UTF-8, a truncated scalar at the end), with and without
`haystackStart`: **74,176 span comparisons, 0 differences**, 19,366 searches on the PikeVM (the lazy DFA quits on a
Unicode word look over non-ASCII bytes). **Teeth**: without the PikeVM's end, 1,734 differences; with `eoiFwd` reading the
byte after the end, 42,930. So the statement each engine needs is the congruence `searchWith i = searchWith i.cut`,
result and cache, with `i.cut` the input on `haystack.extract 0 haystackEnd` (compiled in the scratch tree as
`SearchCut`, with `Input.logical`, `Input.cut`, `logical_eq` (the cut is the haystack when the end is its size),
`cut_logical` and `validE_cut`: `stmt/Stmt.lean`). A field with a default changes nothing for the inputs the port makes
today; but every theorem that quantifies over an `Input` then also speaks of inputs with an end, for which a
specification reading `input.haystack` is false. **Q-88** asks how the specifications follow (A: their definitions read
the cut, no PRIMARY statement's text changes, recommended; B: an end in `Matches`; C: a hypothesis). Count of what A
touches: the four definitions in `SPEC/LeangrepSpec/Defs/`; in the proofs, `haystack.size` 126 lines in 12 files,
`haystackStart` (the twin) 249 in 13, `eoiFwd` 49 in 3, `isImpossible` 27 in 7, the look matcher 31 in 7,
`sparseMatchesAt` 19 in 1.

**4. The prefilters' locality (PR-66 item (c)).** memmem (`Finder.find`: Two-Way, its rare-byte prefilter, `memchr` for one
byte), Rabin-Karp (`findAt`; with a skip table, `Teddy.find`, whose Lean body is `findAtSkip`, equal to `findAt`) and
Aho-Corasick (`tryFindFwd` over either automaton) read only below the span's end: proved in the scratch tree, each with
its axiom guard (`prefilterFind_cut`, `memmemFind_cut`, `rabinKarpFindAt_cut`, `findAtSkip_cut`, `ahoCorasickFind_cut`,
from 21 lemmas over the loops; P21.17). **But not for every `Choice`**: `find_cut` with no hypothesis, which PR-66 and
P21.12's `ponytail` line expected, is false for two choices built by hand (checked by `#eval`): a Two-Way finder whose
critical position lies past its needle (`findSmall.left` reads `hay[pos+j]` for `j` up to it), and a Rabin-Karp skip
table whose offset `k` is not below the hash length (its scan limit `stop - hashLen + k + 1` passes `stop`; and
`findAtSkip` branches on `hay.size < USize.size`, so the copy and the buffer could take different branches).
`RegexMatcher.foldMatchesTo_eq` is stated for every matcher and `Pre` carries no invariant, so the override keeps a
constant-time test, `preLocal c haystack` (false only for those two), and the copy for them. `Skip.new` builds no such
table (`Skip.new_wf`); that `Finder.new` builds no such finder is checked by suite `printer-util`, not proved (the
`ponytail` line's upgrade path). The C of `Teddy.find` ends its last chunk at `stop` and verifies a candidate against
`stop` (`is_prefix`), and suite `teddy` already compares it with the Lean body on random ranges whose `stop` is below the
haystack's size, with needles planted across it; no proof covers the C (A-77's terms), so the equality on the buffer rests
on that suite.

**What was printed, and where it departs from PR-66.**
- **P21.17** (item (c), no `Api` change): every prefilter of the `Pre` strategy searches the buffer, but for the two
  malformed choices of item 4; `find_cut` keeps a hypothesis, `preLocal` with a new meaning (**departs from PR-66**,
  which expected the lemma unconditional). Target `json_invert_8m` (0.805 of the instructions as printed; 0.818 on
  `json_invert_2m`; nothing else moves). Suite `printer-util` gains seven patterns whose needles straddle a range's end
  and four checks (733,121 to 733,125 passed).
- **P21.18** (the engine's cost a match, on the copy, no `Api` change): H and D, written over P21.17. Target
  `one_only_matching_dense` (0.886 of P21.17's instructions as printed; `one_dense_captures` 0.971, `one_only_matching`
  0.990). Two theorems move file (`trySearchFwd_inv`, `DFA.trySearchFwd_spec`, statements unchanged) and the spec graph
  gains one edge (`lazy_dfa_forward_search_correct` uses `lazy_dfa_fast_find_same`; no spec changes class).
  **Departs from PR-66**, which planned the per-match work *with* the end (A-73: "so that the search loops both change are
  proved once"): neither H nor D changes a loop the end changes (H swaps `findFwdImp` for its proved twin, D is a loop of
  the matcher's), and both pay before the end exists (PR-66's estimate put them after it).
- **Not printed: the end of `Input`** (step 5's brief): the field (the `Api` change A-73 decided), the reads listed in
  item 3, the congruence lemmas, the specifications by Q-88's answer, then D on the buffer (the copy gone for the `Core`
  strategy: 0.892 on `one_only_matching_dense` over pre alone, 0.878 over P21.18) and a captures search up to an end for
  the replacer. It waits for Q-88 and for its own planning session: its proofs touch the lazy DFA's, the PikeVM's and
  determinization's (more than one session).
- **The per-match cost proper** (43% allocation after all of it) is left as found: a later brief, the lazy DFA's search
  without `LazyM`'s cells (as P21.4 did for the read-only half).

### PR-71 The end of `Input` planned: P21.19 printed (the field, every search entry on its cut, the specifications on A-80); the engines' own reads a brief (2026-12-05, session 483, status: planned, A-81; PLAN.md P21.19, step 5's brief; P21.19 done and kept, session 484; its item (2) planned in session 485 as P21.20 and P21.21, A-82, PR-72, both done and kept; its item (3) planned in session 488 as P21.22, A-84, PR-73)

Asked by the user (A-81). Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/session483-end-of-input/`
(`runfirst/` the `#eval` and congruence checks, `proto/native-end.patch` the native reads, `bins/` the binaries,
`instr-*.txt` the instruction tables, `P21.19.patch`, `p2119/` a first run of the four commands on a tree still being
edited (not the record), `e2e/` the end-to-end check (the record), `gate/` the timing). Base: `c7a6caa` with the collaborator's rename in `RabinKarp.lean` applied in the scratch worktrees (it is
in no patch), binary `35489f54dab3b5f7` (P21.18's B). Instructions are `perf stat -e instructions:u`, five runs, the
mean; every output was compared with rg's and none differs.

**1. The prototype at HEAD.** PR-70's field and reads, ported over P21.17 and P21.18 (`eoiFwd`, `fwdFinishRO`, the
reverse start's look-behind, `isImpossible`, `isCharBoundary`, the PikeVM's bytes and looks, and P21.18's
`findFwdImpFast`), re-checked (`runfirst/Cong483.lean`): 61 patterns, 74,176 span comparisons of `Meta.Regex`'s four
searches on the buffer with an end against the cut, 0 differences; `findFwdImpFast = findFwdImp` on 690,828 inputs.
**An end past the haystack's size** (which `Input.Valid` excludes but nothing in the code does) differed on 1,394 spans
until `eoiFwd` and `fwdFinishRO` stopped at `min haystackEnd hay.size`; with it, 27,968 comparisons, 0 differences.
**A malformed prefilter breaks the congruence** (`runfirst/BadPre.lean`): a Two-Way finder whose critical position lies
outside its needle (P21.17's `preLocal` case) makes the PikeVM or the lazy DFA on the buffer differ from the cut at
5,676 (finder, haystack, end) triples. An engine that reads the end natively must call its prefilter on the cut when
the prefilter is not local, or `Prefilter.find` must be made local.

**2. The definitions, by `#eval` first** (`runfirst/Defs483.lean`, before any proof): `logical`, `cut` and `toEnd` on
inputs with an end below, at and past the size (past it, no cut); `Input.Valid`'s two bounds; the prefilter's search on
the logical bytes; and the searches on the cut: a `\b` at the end is the end of input (`b\b` matches `ab|c` cut at 2 and
not `abc`), a match past the end is not seen.

**3. The split (rule 7).** The four definitions of `Defs/` are shared by every engine's specification, so an engine
still blind to the end would make its spec false the moment they read `input.logical`. The native reads therefore
cannot land one engine at a time unless the others are made correct first. **P21.19 does that cheaply**: every search
entry runs on `Input.toEnd` (the cut when an end is below the size), which makes every spec true by its proof on the
cut (`Input.toEnd_eq_cut`, the rfl bridges `NFA.inputMatch_cut` and siblings, `Valid.cut`); each later task replaces
one engine's cut with its own reads and one congruence lemma. Proof sites measured with `/usr/bin/grep` for those
tasks: `haystack.size` 132 lines in 10 files of `PROOF/LeangrepProofs/`, `eoiFwd`/`fwdFinishRO` 56 in 4,
`isImpossible` 28 in 6, the look matcher 57 in 15, `sparseMatchesAt` 19 in 1.

**4. Where the plan departs from A-80 and PR-70.**
- **The entry cut** (`Input.toEnd`, a `ponytail:` line) is new: A-80 and PR-70's brief put the field, the reads and the
  congruence lemmas in one first task. Here the first task is behaviour-neutral scaffolding and the reads come after.
- **The old definitions kept under `H` names** in `PROOF/` (`NFA.InputMatchH`, `HalfSpecH`, `StartsH`,
  `PrefilterSkipsH`, `Meta.InputMatchH`, `HalfSpecH`, `Input.ValidH` with `noEnd : haystackEnd = haystack.size`), so the
  engines' internal proofs keep their meaning under a rename; A-80 spoke only of the four definitions.
- **The spec graph unchanged on purpose**: a first version proved the `meta` and matcher proofs from the `H` forms and
  turned `lazy_dfa_forward_search_correct` and `regex_half_search_correct` from SECONDARY into PRIMARY; the `H` forms are
  now derived from the spec theorems (`DFA.trySearchFwd_specH`, `Regex.searchHalfWith_specH`) and the graph regenerates
  to the same bytes.
- **`specs.csv` and the README**: A-80 asked for "the haystack up to its end"; the two PRIMARY rows that speak of a
  search window (`regex_is_match_correct`, `pikevm_search_correct`) say "a valid search window of the text up to its
  end", with their docstrings; the Correctness README says what the text is. No other row speaks of the haystack.
- **`isImpossible` compares `input.end` with `min haystackEnd haystack.size`**, not `haystackEnd`, for the same reason
  as item 1's end past the size.
- **The dense DFA (`Dfa/Search.lean`) is left out**: only bstr's grapheme machines run it, on whole haystacks.
- **Internal theorems on `Input.ValidH`**: every internal theorem that took `Input.Valid` takes `ValidH` (the old
  `Valid` with `noEnd : haystackEnd = haystack.size`). Formally a stronger hypothesis, but before P21.19 `Input` had no
  end, so the inputs those theorems covered are exactly the `noEnd` ones; inputs with an end are covered by the spec
  theorems through the cut. The mechanical rename also moves `NFA.InputMatch.not_done` and `start_le` to
  `NFA.InputMatchH.*`, statements unchanged but the definition's name. No axiom guard is removed.
- **The SECONDARY docstrings keep "a valid search window"** (`SECONDARY_SPECS/RegexEngine.lean`,
  `LiteralShortcuts.lean`): `Input.Valid` now bounds the window by the end, so the words stay true; A-80 asked only
  for `specs.csv` and the READMEs.

**5. Measured.** P21.19 as printed ÷ P21.18 (`0d633b2611a0faaf` ÷ `35489f54dab3b5f7`): 1.000 to 1.011 on the nine lines
of P21.17's script (`ml_dense_4m` 1.011, `one_only_matching_dense` 1.006, `one_dense_captures` 1.005: `toEnd`'s test a
search, presumably: not profiled). The prototype `proto2` (`proto/proto2.patch`: the native reads of item 1 and `coreMatches`/`coreFind` on the buffer with
`haystackEnd := stop`, over P21.18's tree, without P21.19's cut; `4b8bcf2bcfd46b6f`) ÷ P21.18: `one_only_matching_dense`
0.877, `one_dense_captures` 0.953, `one_only_matching` 0.985, the other six 0.996 to 1.003. Session 480's estimate for
the matcher's end over P21.18 was 0.878.

**What was printed:** P21.19 (PLAN.md, after P21.18). **Left as a brief** (step 5): (2) the lazy DFA's own reads with
its congruence lemma and the prefilter's locality, then the matcher's end (`coreMatches` on the buffer) and P21.12's
override for the strategies that still cut; (3) the PikeVM's own reads with its congruence lemma, then `meta`'s entries
without `toEnd`, then the replacer's captures up to an end. **(3)'s gain is not measured**: the replacer's copy is in
`Printer/Util.lean`'s `replaceAll`, and grep-matcher's `Matcher.capturesAt` takes no end, so the search there needs an
`Api` change of grep-matcher's, which this session did not prototype; `proto2`'s 0.953 on `one_dense_captures` is the
matcher's end and the engines' reads. Beside them, the engine's cost a match proper stays the later brief it was.

### PR-72 The lazy DFA's reads of the end and the matcher's end printed; the PikeVM's reads measured, a brief; the replacer's captures a question (2026-12-07, session 485, status: planned, A-82; PLAN.md P21.20 and P21.21, step 5's brief; Q-89 and Q-90 answered A and B, A-83; P21.20 and P21.21 done and kept; its brief planned in part in session 488 as P21.22, A-84, PR-73, the replacer's captures a brief)

Asked by the user (A-82). Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/session485-end-of-input/`
(`runfirst/` the congruence checks, `Cong485.lean` and its output `cong485-T2f.txt`; `proto/` the printed patches as
drafted, `native-all.patch` every engine's own reads and `native-all-replacer.patch` the replacer's end, both without
proofs; `bins/` the binaries; `instr/` the instruction tables; `e2e/` the end-to-end check of the printed tasks (the
record); `gate/` the timing). Base: `f6f4332` with the collaborator's rename in `RabinKarp.lean` applied in the scratch
worktrees (it is in no patch). Instructions are `perf stat -e instructions:u`, five runs, the mean; every output was
compared with rg's and none differs.

**1. The reads, by `#eval` first** (`runfirst/Cong485.lean`, on the objects of P21.20 and P21.21): `Meta.Regex`'s four
searches on the buffer with an end against the cut, 61 patterns on 14 buffers, every span and every end, the caches
field by field: 74,176 comparisons, 0 differences; the lazy DFA alone (`trySearchFwd`, `trySearchRev`), 120,144
comparisons, 0 differences, 12 patterns with a prefilter; an end past the size, 27,968 comparisons, 0 differences;
`findFwdImpFast = findFwdImp` on 690,828 inputs; a malformed Two-Way finder (critical position past its needle), 0
ends where the buffer and the cut differ (session 483's prototype, which called it on the buffer, differed at 5,676).

**2. The proofs.** Two new modules, `Hybrid/SearchEnd.lean` (the lazy DFA's congruence: two inputs that agree below the
end search alike, forward and reverse, by strong induction over the loops, `FwdSame` and `RevSame`) and
`GrepRegex/PrefilterCut.lean` (the prefilter's `_cut` lemmas, moved). No SPEC file changes and the spec graph
regenerates to the same bytes (`graph-same`, `md-same`) after each task. Axiom guards: 634 to 639, none removed. 44 new
internal theorems (40 and 4), none removed; restated: `trySearchFwd_inv`, `eoiFwd_run_lt`, `eoiFwd_run_ge`,
`fwdLoopRO_input` (and `RoSame`), `findAt_core`, `coreMatches_eq`, each covering every input it covered.

**3. Where the plan departs from PR-71 and step 5's brief.**
- **`trySearchFwd` and `trySearchRev` keep the cut in three cases** (`DFA.endInput`) instead of dropping `toEnd`: in
  UTF-8 mode for a regex that can match the empty string (`skipSplits` reads `Input.isCharBoundary` of the haystack,
  which PR-70's prototype made read the end; that read is shared with the PikeVM and `meta`, so it goes with item (3)),
  for a span that ends past the end (`Hybrid.Regex.trySearch` builds the reverse input from the forward match's end,
  which no theorem bounds by the end; no valid input has such a span), and for a prefilter that is not local.
- **The prefilter: "the native search cut by `preLocal`"**, the first of the brief's two ways: `preLocal`'s body moved
  to `Util.Prefilter.Choice.isLocal` (the lazy DFA reads it), with the `USize` test, which was the Rabin-Karp case's, now
  first for every choice (the lazy DFA's lemmas need the bound for every prefilter; no haystack that size exists, so no
  search changes). `Prefilter.find` is not made local: that needs a proof that `Finder.new` builds a local finder.
- **The prefilter's `_cut` lemmas moved** from `FoldMatches.lean` to the new `PrefilterCut.lean`, unchanged, because the
  lazy DFA's proofs need them and `FoldMatches.lean` imports `SearchRO.lean`.
- **The lemmas are on `Input.EndOk`** (`end_le`, `hend_le`, `hs_le`), not `Input.Valid`: the reverse inputs
  `Hybrid.Regex.trySearch` builds are not known to be valid, and `size_lt` is not needed.
- **The matcher's end comes before the PikeVM's reads**: `coreFind`'s PikeVM fallback (a quit or a give-up of the lazy
  DFA) goes through `Input.toEnd`, the copy, so the gain is the lazy DFA's. P21.12's override keeps the copy for the
  other strategies, as the brief said.
- **Item (3) is not printed**: split off by rule 7, and measured with no gain of its own (item 4).

**4. Measured** (A is P21.19's binary, `0d633b2611a0faaf`). P21.20 as printed (`411a373edd3f5941`) ÷ A: 1.000 to 1.007
on the nine lines of P21.17's script (`one_only_matching_dense` and `one_dense_captures` 1.007). P21.21 as printed
(`4de6347868c3a70b`) ÷ P21.20: `one_only_matching_dense` **0.876**, `one_dense_captures` 0.951, `one_only_matching`
0.980, the other six 1.000 to 1.001; on `one.txt`, `-o -c '\b\w{12}\b'` and `--count-matches` of it 0.996, `-o -r x
'\b[A-Z]\w+'` 0.972. Session 483's `proto2` gave 0.877, 0.953 and 0.985 over P21.18. The all-native prototype
(`native-all.patch`: P21.20 and P21.21's reads, the PikeVM's byte transitions and look-around reading the end
(`LookMatcher.matchesTo`), the PikeVM's and `meta`'s entries without `toEnd` but in `DFA.endInput`'s cases;
`39751415fe3ae2bc`) ÷ A: `one_only_matching_dense` 0.881, `one_dense_captures`
0.963, `one_only_matching` 0.987, `ml_dense_4m` 1.008, the two `\b\w{12}\b` cases **1.026**, `-o -r x '\b[A-Z]\w+'`
0.988; the PikeVM's reads of the end cost more there than the copy they save (not profiled).

**5. The replacer's captures (Q-89).** `native-all-replacer.patch` over the all-native prototype: grep-matcher's
`Matcher` gains `capturesAtTo` with a default body that cuts, `RegexMatcher` overrides it with `haystackEnd := stop`,
`Printer/Util.lean`'s `replaceWithCapturesInContext` takes the end and `replaceAll` no longer extracts
(`2e92fa26750ddf0c`) ÷ the all-native prototype: `-r Z 'the'` **0.834**, `-o -r x '\b[A-Z]\w+'` 0.954, `-r '$1'
'(\w+)ing\b'` 0.955, `tree -r X 'fn [a-z_]+'` 0.935; every output rg's. It is an `Api` change, so it is Q-89's, and
item (3) is planned with it or not at all.

**6. The time estimate** (`gate/` of the evidence; one schedule A, B, B, A of P21.20's gate as printed, after the
end-to-end check; batch start loads 1.98, 1.69, 1.90 and 1.81, rising to 2.4 to 4.0 within the batches from another
session's processes): every exit 0, `Checks passed` in both files; the controls `ELIGIBLE REGRESSIONS: none.`; the 54
cases one eligible regression, **`ml_dense_4m`** (85.4 to 95.3 ms on the medians, +11.6%: 83 ms in both A batches, 93
and 90 ms in the B batches, rg steady at 15 ms), and two eligible "gains" (`one_invert` −33.5%, `one_every_line`
−27.3%) from the fourth batch (A), in which rg's and GNU grep's own times doubled on `one_invert`. `ml_dense_4m`'s
instructions are the same in A and B (1,286.6 M), its cycles are not: 352 to 363 M for A, 371 to 385 M for P21.20's B
and 372 to 375 M for P21.21's (`perf stat -e cycles:u`, ten runs a reading), so the change is presumably code layout,
not work, and P21.21 neither adds to it nor takes it back. Re-measured at a quiet load (1-minute load 1.7 to 2.6):
cycles 347 to 352 M (A) against 373 to 392 M (P21.20) and 370 to 382 M (P21.21); wall time 85 to 86 ms against 90 to
93 ms and 87 to 93 ms, so about 6%, less than the schedule's 11.6% but the same sign. Under Phase 18's rules the
building session would probably run one confirmation schedule for it; a confirmed regression makes P21.20 `[~]` (its
step 6) and stops P21.21. Whether that rule applies here is **Q-90**.

**What was printed:** P21.20 and P21.21 (PLAN.md, after P21.19). **Left:** step 5's item (3) and the replacer, a brief
waiting on Q-89; beside them, the engine's cost a match proper, the later brief it was.

### PR-73 The PikeVM's reads of the end and `meta`'s entries without `toEnd` printed (P21.22); the replacer's captures a brief; the gates and the spec graph questions (2026-12-07, session 488, status: planned, A-84; PLAN.md P21.22, step 5's brief; Q-91 and Q-92 answered B and A, A-85)

Asked by the user (A-84). Evidence (not a dependency): `/home/semar/.cache/leangrep-baselines/session488-step5-rest/`
(`runfirst/` the congruence checks, `Cong488.lean`, `build.sh` (its native build) and its outputs; `proto/` the
patches: `P21.22.patch` as printed, `T2-replacer-code.patch` the replacer alone, without proofs; `bins/` the binaries;
`instr/` the instruction tables; `teeth/` the breaks, `run-teeth.sh` and a directory a break; `e2e/` the end-to-end
check of the printed task; `gate/` the timing). Base: `a712a0f` with the collaborator's rename in `RabinKarp.lean`
applied in the scratch worktree (it is in no patch). Instructions are `perf stat -e instructions:u`, five runs, the
mean; every output was compared with rg's and none differs.

**1. The reads, by `#eval` first** (`runfirst/Cong488.lean`, built natively on this patch's objects): (1)
`Meta.Regex`'s four searches on the buffer with an end against the cut, 61 patterns on 14 buffers, every span, every
end from one below the span's end to the size, anchored and not, `haystackStart` 0, the span's start and one past it,
the caches field by field: 1,133,502 comparisons, 0 differences; (5) the PikeVM alone (`searchSlots`, `searchHalf`,
`isMatch`), UTF-8 and not: 755,668 comparisons, 0 differences; (6) `LookMatcher.matchesTo` against `matches` on the
extract, the eighteen looks, every position, start and end, two line terminators: 496,872 comparisons, 0 differences.
The run prints out-of-bounds panics (a `[i]!` past the size, which returns a default: 440,932, 43,794 and 124,656), all
from inputs outside the engines' domain (a span past the end, a `haystackStart` past the span's start, a position past
the end); restricted to the domain, the three sections compare 610,732, 610,732 and 90,108 times, with 0 panics and 0
differences. **Teeth** (`teeth/`, each break alone over the patch, the
binary rebuilt): `IsWordChar.afterTo` decoding to the size, 4,738, 9,118 and 194 differences in the domain, and
`lake build` stops at `afterTo_eq`; the byte transition without its end test, 4 and 3,656, stopping at
`PikeVM.next_spec`; `PikeVM.endInput` without its prefilter test and `Regex.endInput` without its anchored or its
`haystackStart` test, 0 differences (no input of the check reaches those cases with another answer: those cuts are for
the proofs), stopping at `PikeVM.searchImp_endInput` and `Regex.strat_endInput`.

**2. The proofs.** Option G of the session: the PikeVM's semantic definitions and theorems read `input.logical` (the
haystack up to its end) where they read `input.haystack`, which covers every input they covered (for an input with no
end below its size the two are equal, `Input.logical_eq`); the theorems with `hv : input.ValidH` bridge the two where
they meet the lazy DFA's paths (`Determinize`, 13 lines; `Hybrid/Dfa.lean`, 24). A congruence (`PikeSame`,
`PikeVM.searchImp_same`): two inputs with the same logical haystack, bounds and flags are searched alike, the cache
included, each `partial_fixpoint` loop by `delta` and `congr` on its functional. Then `PikeVM.searchImp_endInput` (a
new module, `PikeVMEnd.lean`, after `Hybrid/SearchEnd.lean` where the prefilter's locality is proved), and in `Meta`
the strategy's searches on an input and its cut, from which `Regex.searchWith_run` and the other entries keep their
statements on `input.toEnd`. `lake build` 416 jobs; 49 new axiom guards, one a new theorem (639 to 688; corrected in session 488, continued (4),
from 47 and 686), none removed, every one
`[propext, Classical.choice, Quot.sound]` or fewer; no spec theorem's statement changes.

**3. Where the plan departs from step 5's brief.**
- **Item (3) is one task**, as the brief has it (the PikeVM's reads and `meta`'s entries are proved together: `meta`'s
  `Core` strategy reads the PikeVM's `searchSlots_toEnd`).
- **The PikeVM and `meta` keep the cut in some cases**, as P21.20's lazy DFA does: the PikeVM in `DFA.endInput`'s three
  (a UTF-8 regex that can match the empty string, a span past the end, a prefilter that is not local); `meta` for a
  span past the end or starting before `haystackStart` (P21.20's lemmas assume `haystackStart ≤ start`) and for the
  `Pre` strategy when its prefilter is not local or the search is anchored (`Choice.prefix` has no locality lemma).
- **The PikeVM's internal theorems are restated on `input.logical`** instead of being given a hypothesis that the input
  has no end: a hypothesis would cover fewer inputs than they covered; `input.logical` covers them all.
  `Determinize`'s `StepOf` and `CoversNC` and `Hybrid/Dfa.lean`'s `match_cut`, `match_cut'` and `match_cut''`, which
  hold the PikeVM's `Useful` and `Threads`, follow.
- **`searchSlots_eq`, `searchHalf_eq`, `isMatch_eq` and `PikeVM.search_spec` move to a new module**
  (`PikeVMEnd.lean`, statements unchanged): the prefilter's locality (`Hybrid.prefilter_cut`, `GrepRegex.Choice`'s
  lemmas) is proved in modules that import the PikeVM's proofs.
- **The replacer's captures are not printed** (A-84): split off by rule 7. Its prototype needs, by Phase 18 rule 1, a
  theorem that the new `replaceAll` equals the old; its interpolation and `bytes.extract` read the buffer where the old
  read the copy. The brief names the way: `capturesAtTo` with its override proved equal to the default (as
  `foldMatchesTo_eq`, through `input_cutAt` and `Regex.searchSlotsWith`'s statement on `toEnd`), the replacer's loop
  through it, and the replacer's own reads clamped to the end (a copy of `haystack.extract 0 stop` read at `[a, b)` is
  the buffer read at `[a, min b stop)`), which needs no bound on the captures and no `Api` change but the method.

**4. Measured.** P21.22 over P21.21 (A `bins/HEAD`, B `bins/P21.22-B`, both built in the scratch worktree with the
rename; the printed hashes are the end-to-end check's):

A `4de6347868c3a70b` (P21.21's B), B `2aafc8cdcb147a0c`:

| case | rg | A | B | B/A |
|---|---:|---:|---:|---:|
| json_invert_8m | 5331.9 | 8536.0 | 8536.0 | 1.000 |
| json_invert_2m | 540.8 | 894.2 | 894.2 | 1.000 |
| one_only_matching_dense | 679.2 | 4516.1 | 4516.1 | 1.000 |
| one_dense_captures | 62.7 | 699.5 | 701.0 | 1.002 |
| one_only_matching | 87.1 | 326.4 | 328.0 | 1.005 |
| one_count_matches_dense | 327.5 | 1603.1 | 1603.1 | 1.000 |
| ml_dense_4m | 168.0 | 1291.7 | 1292.5 | 1.001 |
| ctl_one_literal | 11.8 | 22.8 | 22.8 | 1.000 |
| ctl_tree_literal | 37.8 | 162.4 | 162.4 | 1.000 |
| one_unicode_boundary | 2093.1 | 9903.3 | 10133.6 | 1.023 |
| x_unicode_b_o | 2118.2 | 10165.1 | 10395.6 | 1.023 |
| x_unicode_b_count | 2118.2 | 10165.1 | 10395.6 | 1.023 |
| x_unicode_b_r | 1881.4 | 13616.1 | 13752.1 | 1.010 |
| x_r_lines | 90.5 | 1067.1 | 1067.4 | 1.000 |
| x_r_caps | 179.8 | 2344.2 | 2360.6 | 1.007 |
| x_r_tree | 91.2 | 662.1 | 662.2 | 1.000 |

**5. The replacer's captures** (the prototype `proto/T2-replacer-code.patch` over P21.22 as printed, code only):

A is P21.22's binary (`2aafc8cdcb147a0c`), B the prototype's (`742c545fbc48ab8c`):

| case | rg | A | B | B/A |
|---|---:|---:|---:|---:|
| json_invert_8m | 5331.9 | 8536.0 | 8531.9 | 1.000 |
| json_invert_2m | 540.8 | 894.2 | 893.8 | 1.000 |
| one_only_matching_dense | 679.3 | 4516.1 | 4516.1 | 1.000 |
| one_dense_captures | 62.7 | 701.0 | 651.2 | 0.929 |
| one_only_matching | 87.1 | 328.0 | 318.7 | 0.972 |
| one_count_matches_dense | 327.5 | 1603.1 | 1604.0 | 1.001 |
| ml_dense_4m | 168.0 | 1292.5 | 1293.3 | 1.001 |
| ctl_one_literal | 11.8 | 22.8 | 22.8 | 1.000 |
| ctl_tree_literal | 37.8 | 162.5 | 162.5 | 1.000 |
| one_unicode_boundary | 2093.1 | 10133.6 | 10133.6 | 1.000 |
| x_unicode_b_o | 2118.3 | 10395.6 | 10395.6 | 1.000 |
| x_unicode_b_count | 2118.3 | 10395.6 | 10395.6 | 1.000 |
| x_unicode_b_r | 1881.4 | 13752.1 | 13187.0 | 0.959 |
| x_r_lines | 90.5 | 1067.4 | 910.5 | 0.853 |
| x_r_caps | 179.8 | 2360.6 | 2265.6 | 0.960 |
| x_r_tree | 91.3 | 662.4 | 623.8 | 0.942 |

Over P21.21 (P21.22 and the replacer together): `one_dense_captures` 0.931, `one_only_matching` 0.976,
`x_unicode_b_r` 0.968, `x_r_lines` 0.853, `x_r_caps` 0.966, `x_r_tree` 0.942; `one_unicode_boundary` 1.023 (P21.22's).

**6. The gates (Q-91).** P21.22 has no target and costs 1.023 of the instructions on the Unicode word-boundary cases (1.010 for `x_unicode_b_r`); the replacer's gain on the
bench's one replacer case, `one_dense_captures`, is 0.929 of the instructions, expected near −7% on the medians, short of
rule 4's −8%. Q-91 asks how to read the two gates; the plan is printed with the rules as they stand (B).

**7. The spec graph (Q-92).** `SRC/TOOLS/SpecGraph.lean` over P21.22's proofs gives 14 new edges and no other change
(no edge removed, no class changed; `specs.csv`, the statements, the docstrings and the READMEs untouched; no README
or docstring names what these proofs rest on): `regex_is_match_correct` and `regex_half_search_correct` gain
`lazy_dfa_fast_find_same` and the three memchr specs, `fast_line_search_same_drain` and `fast_line_search_same_summary`
the three memchr specs. Probed constant by constant (a copy of `SpecGraph.lean`'s walk from a named lemma):
`Hybrid.DFA.trySearchFwd_cut` (P21.20) reaches the four specs; `Meta.Core.isMatch_cut` reaches them through it, and so
`Regex.isMatchWith_run`; `Meta.Pre.search_cut`, `PikeVM.searchImp_endInput`, `Hybrid.prefilter_cut_le` and
`Regex.isImpossible_endInput` reach none. The proposal: accept the edges (Q-92 A), the two regenerated files in
P21.22's patch.

**What was printed:** P21.22 (PLAN.md, after P21.21), waiting for Q-92. **Left:** the replacer's captures, a brief (step
5's brief); beside it, the engine's cost a match proper, the later brief it was.

### PR-74 The PRIMARY specs reviewed against the VeriApps page: 7 of 30 kept, the English corrected, the gitignore spec composed (2026-12-09, session 490, status: accepted and done, A-87; two verdicts of the table changed by the session, for the user to confirm: A-87)

**Why.** The staging page of leangrep (certificate 6137, commit `0ad0dcf`) lists "30 promises" and four headline
lines of what is proved. Read against the Lean statements (the same 30 at HEAD; only two descriptions reworded since,
A-80), most of the 30 were PRIMARY only because no other spec's proof used them, and several descriptions said more,
or other, than their statements.

**1. Kept as PRIMARY (A-87's test):** the yes/no regex check, the matcher's two line searches, the matcher built from
the patterns, the glob set, the gitignore rule (composed, item 3) and the combination of the ignore sources.

**2. Made SECONDARY (23), with the reason:**
- `pikevm_search_correct`, `literal_alternation_search_correct`: parts of `regex_is_match_correct`, which covers their
  paths; the PikeVM's is stated against the state machine, not the patterns.
- `no_match_contains_line_terminator`: the field `Built.lineTerm` that `matcher_built_from_patterns` already gives.
- `core_half_search_falls_back`, `core_is_match_falls_back`, `core_search_slots_falls_back`: they assume that the lazy DFA
  answers as the PikeVM does, which is nearly their conclusion; the forward searches are proved without it
  (`regex_half_search_correct`, `regex_is_match_correct`), and no proof discharges `HypHalf` or `HypIsMatch`.
- `utf8_ranges_first`, `utf8_ranges_last`, `utf8_ranges_ordered`: weaker than the SECONDARY `utf8_ranges_exact`.
- `byte_class_negation_exact`, `char_class_negation_exact`: lemmas of the parser and translator, which are not proved.
- `runnable_regex_semantics_agrees`, `runnable_glob_semantics_agrees`: both sides are definitions of `SPEC/Defs`.
- `line_stepper_correct`, `locate_line_correct`, `trim_line_terminator_same`: helpers.
- `fast_line_search_same_io`, `_summary`, `_drain`: a fast version equal to a plain one (A-71's `_eq`).
- `search_path_same`, `search_stdin_same`: hold by `rfl` (`searchPathOn` is defined as the right side).
- `memrchr2_finds_last`, `memrchr3_finds_last`: their only caller is `Dfa/Accel.findRev`, the dense DFA's backward
  search; leangrep runs the dense DFA forward only (bstr's graphemes, `Printer/Standard.lean`).

**3. New PRIMARY spec `gitignore_matching_rule_decides`.** `gitignore_last_rule_decides` takes an arbitrary predicate
`M` for "matches"; the new spec puts it together with `glob_set_matches_exactly` for a `Gitignore` that
`GitignoreBuilder.build` made from a builder with one glob for each rule (`b.builder.size = b.globs.size`, which `new`
and `addLine` keep): the last rule whose glob matches (`GlobMatches`) decides. Proof:
`GitignoreBuilder.build_matchedStripped` (`PROOF/LeangrepProofs/Ignore/Gitignore.lean`, one new axiom guard); the old
spec is SECONDARY and used by it.

**4. The English corrected** (docstrings and `specs.csv`; no statement changed):
- "the fast single-word search agrees with the simple word search" is `TwoWayAgrees`, memchr's Two-Way **substring**
  search; it now says so (five specs).
- `matcher_built_from_patterns` said the matcher is "faithful to" your patterns, with -x and -w "applied": it ties
  the matcher to the parsed form (HIR) the unproved parser and translator produce, and to what `intoWholeLine` and
  `intoWord` return. It now says that, and that the parser, the translator and the meaning of -x and -w are tested.
- "well-formed patterns" means a well-formed parsed form; the regex and line-matching specs say so.
- `candidate_line_search_correct`: the byte is any line terminator or never-matching byte, the position an end.
- `pikevm_search_correct`: names its start-state hypothesis (`StartsAnchored`) and that its matches are the machine's.
- `ignore_sources_combine`: an answer of the overrides decides alone (it may be an ignore for a path no whitelist
  glob matches, not only a match).
- `gitignore_last_rule_decides`: the rules the glob set reports, not the rules that match.

**5. The VeriApps page** (not in this repository; for whoever maintains `apps.json`): "answer exactly as the
patterns' mathematical meaning says" leaves out the unproved parser and translator; "Tested: the fast lazy DFA
answers as the PikeVM does" is stale for the headline specs (item 2); "the fast word search and the Two-Way substring
finder" are one assumption; the backward byte searches are not run; the glob line drops `RegexAgrees`. "30 promises"
and "two C files" describe certificate 6137 and change with the next certificate (7 promises; `leangrep_teddy.c`
makes three C files at HEAD).

**Left open:** the wanted PRIMARY specs no proof reaches yet (the README's open obligations: the printed lines equal
rg's, Security, Privacy, Stability).

### PR-75 A theorem that the printed lines are exactly the matching lines: plain output, the reader path (2026-12-10, session 491, status: accepted, A-89; planned as PLAN.md Phase 22)

**Why.** The user wants to state that leangrep prints exactly the lines that match. The regex engine's side is proved
(Phase 20, `candidate_line_search_correct`, `line_match_check_correct`), but nothing connects the matcher's answers to
the printer's bytes: the searcher's loops, its line buffer, its decoder and the printer are unproved (the Correctness
README's open obligation).

**The statement** (type-checked in session 491; PLAN.md Phase 22 prints it, and P22.8 makes it the PRIMARY spec):
for a matcher built from patterns (`TranslatesWFOn`, `TwoWayAgrees`) whose line terminator, if any, is `\n` and whose
HIR has no CRLF-aware anchor (`NoCRLFAnchor`), a plain searcher and printer configuration (`Config.PlainLines`,
`StandardConfig.PlainLines`, an output without colour), an input of fewer than `USize.size / 2` bytes that does not
start with a byte-order mark or is searched with BOM sniffing off (`StartsWithBom`: UTF-8 or UTF-16) and has no binary
byte the configuration looks for, and any read schedule,
`searchReaderWith` returns `.ok` and the printer's output is what it was, then `printedLines chir.searchHir 10 input`:
each line whose content (without its terminator) the matcher's HIR matches, searched as a haystack of its own, in
order, with its terminator.

**Evidence** (scratch programs of session 491, not kept; P22.1's suite keeps the second):
1. rg and leangrep against a per-line reference (each line searched as a file of its own): 60 cases, no difference,
   including `\A`, `\z`, `(?-m)^`, `(?-m)$`, `^$`, `x*`, a missing last terminator and a 70,000-byte line in a file over
   64 KiB. **Not for CRLF-aware anchors** (`^`, `$` under `R` or the builder's `crlf`): a `$` between `\r` and `\n` does
   not hold in the file but holds at the end of the line searched alone, so rg prints no line ending in `\r\n` for
   `(?mR)\r$`. Hence `NoCRLFAnchor`; the check also found Q-94.
2. `searchReaderWith` against the runnable statement: suite `printed-lines`, 26,549 comparisons within the hypotheses
   (ten matcher configurations, 20 patterns) and 1,420 variants of the fields they leave free (BOMs with sniffing off,
   binary detection on inputs without the byte, pattern arrays of other sizes, an output that already holds bytes,
   colours, every printer field `PlainLines` does not pin), no difference. Its
   controls: a wrong statement (lines matched with their terminator) differs 3,433 times, CRLF-aware anchors 30 times,
   UTF-16 BOMs with sniffing on (transcoded) 3 of 3, and a matcher with a NUL line terminator is refused
   (`checkConfig`); hence each new hypothesis.
3. The fast path is per-line because a pattern with `\A` or `\z` cannot take it (`ConfiguredHIR.lineTerminator`;
   `removeMatchingBytes` removes `\n` for every haystack anchor): 248 matchers, no counterexample. For the others
   without a CRLF-aware anchor a match inside a line of the buffer is a match of the line: 29,810 starts, no
   counterexample; 606 on haystack anchors and 88 on CRLF-aware ones (`(?mR)$` takes the fast path).
4. The `repeat` loops of `ReadByLine.run` and `LineBuffer.fill` unfold (`Lean.Loop.forIn_eq_of_monadTail`; the
   searcher's monad over `Id` has `MonadTail`).

**The plan** (PLAN.md Phase 22): P22.1 the definitions and the suite (done); P22.2 the runnable form and lines; P22.3
the fast path's two lemmas; P22.4 the slow path (two `private` definitions made public, no behaviour change); P22.5 the
fast path and `matchByLine`; P22.6 the readers; P22.7 the line buffer; P22.8 `ReadByLine.run`, `searchReaderWith` and
the PRIMARY spec with its SECONDARY parts.

**Not proved by it** (its English will say so): the reads of a real file (IO and the C shim), the write to stdout
(`DrainSink`, A-75), that the flags of `rg PAT FILE` give these configurations (tested by `scripts/difftest.sh`), and
every option outside plain output (line numbers, paths, `-v`, context, `-c`, `-o`, colour, binary files, BOMs with
sniffing on, `--crlf` and CRLF-aware anchors), each a later proposal.

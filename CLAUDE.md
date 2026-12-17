# leangrep: working rules

A port of ripgrep 15.2.0 from Rust to Lean 4, done over many sessions. A session starts with
no memory of earlier ones: everything it needs is in these files.

| File | Holds |
|---|---|
| `CLAUDE.md` | These rules and conventions. |
| `PLAN.md` | The survey, the phases, and every task with its "done when" line. |
| `PROGRESS.md` | The session log, the stub list, performance notes. |
| `DECISIONS.md` | Decisions that bind the work, open questions, proposals. |
| `PORT_MAP.md` | Each Rust file, its Lean module, its status. |
| `SCOPE.md` | Which rg flags are core, later or skipped. Accepted by the user as the starting scope. |
| `TESTING.md` | How every kind of test works and how to add to it. |

## Rules for every session

1. **Start** by reading `CLAUDE.md`, `PLAN.md`, the last three entries of `PROGRESS.md`, and
   `DECISIONS.md`. Then pick the next unblocked task (PLAN.md says how) and do only that task.
2. **Never mark a task done unless its tests pass.** Compiling is not done. "Done" means the
   task's "done when" line in PLAN.md is true, and you ran the commands and saw it.
3. **No `sorry`, and no panic used as a placeholder, in committed code.** Anything stubbed is
   marked `STUB` in a comment and listed under "Stubs" in PROGRESS.md.
4. **Do not silently redesign earlier modules or the plan.** Write the proposal in
   DECISIONS.md part 3 first. Small fixes to a module's internals are fine; changing an
   `Api.lean`, a decision, a tier in SCOPE.md, or a "done when" line is a redesign.
5. **Follow the Rust structure** (same files, same function names, same order) unless there is
   a Lean-specific reason not to. Log the reason in PROGRESS.md and in the module's header.
6. **Correctness before performance.** Note performance problems under "Performance notes" in
   PROGRESS.md instead of optimising. Mark a deliberate shortcut in the code with
   `-- ponytail: <its limit>, <the upgrade path>`.
7. **If a task is bigger than one session,** split it in PLAN.md (P2.4 becomes P2.4a, P2.4b,
   each with its own "done when"), finish a coherent piece, and log the rest.
8. **Keep `SRC/reference` read-only.** Never edit, build inside, or commit it.
9. **End** by updating `PORT_MAP.md` (status column) and `PROGRESS.md` (a new entry), then
   commit. Do not push.

Also:

- Do not weaken a test to make it pass. If a test from the Rust sources or a golden record
  disagrees with the port, the port is wrong, or the disagreement is a decision to record.
- A skipped test is not a passing test. Report passed, failed and skipped counts as printed.
- Before reporting a task done, run all four commands in "Build and test" below.
- A theorem of `LeangrepProofs` that stops compiling is a failing test: repair the proof or undo
  the change. Never delete or weaken a theorem.
- Questions only the user can answer go in DECISIONS.md "Open questions". Carry on with work
  that does not depend on the answer.

## Facts to know

- **Toolchain:** Lean `v4.35.0-rc3` (`SRC/LEAN/lean-toolchain`; it was `v4.35.0` until the VeriApps move:
  VeriLib builds releases only with the toolchains its builders pin, and `v4.35.0-rc3` is the one
  pinned for Linux, macOS and Windows alike). No Lake dependencies: Mathlib, CsLib and
  Batteries were evaluated and rejected for the port (D-020). Changing either needs a proposal.
  The build file is `lakefile.lean` (not TOML: it builds C).
- **A C compiler is a build dependency.** `c/leangrep_os.c`, the C side of `Leangrep/Os/IO.lean`
  (listing, opening and `stat` by bytes: A-18, D-030), is built with the system `cc` and libc
  headers (the toolchain's own clang has none, D-028). The only other C in the port is
  `c/leangrep_memchr.c`, libc's `memchr` and `memrchr` behind `Memchr.memchr` and
  `Memchr.memrchr` (P13.12, A-26), and `c/leangrep_teddy.c`, Teddy (SSSE3 and AVX2 on x86-64, a
  scalar scan elsewhere) behind `Teddy.find` (P21.16, A-77), built the same way. The pure core has
  no other C.
- **Reference:** `SRC/reference` is gitignored. If it is missing, run
  `SRC/scripts/fetch-reference.sh`. Versions are in DECISIONS.md D-001 and D-002.
- **Oracle:** differential tests compare with real `rg` 15.2.0 and refuse any other version.
- **The port behaves like `rg -j1 --no-mmap`** (D-009), on Linux only (D-014).
- **Git:** commit directly to `main`. Do not push and do not create branches; the user will
  say when to start branching (D-019). Exception (A-16): in a parallel run the coordinator
  gives each implementer a git worktree on its own branch; commit on that branch, and follow
  the PLAN.md "Parallelism" section of your tasks ("P11.9a to P11.13", or "P11.14 and P11.15")
  for the files several tasks share. Exception (A-29): each of the steps P18.2 to P18.6 of PLAN.md
  Phase 18 is built in its own worktree on its own branch and merged into `main` only if it is
  faster (Phase 18 rules 4 to 6); P18.1 goes to `main` directly. While a step is being built, the
  markers and PROGRESS.md entries of its tasks are in that worktree (`git worktree list`): read
  PLAN.md and PROGRESS.md there, and run every command there (PLAN.md P18.2, P18.3, P18.4, P18.5 and P18.6; A-30, A-31, A-32, A-36, A-37).

## Build and test

Run `lake` from `SRC/LEAN` (the Lake project) and the scripts from the repository root, as
`SRC/scripts/<name>`.

| Command | Does |
|---|---|
| `lake build` | Builds the library, the C shim and `leangrep`, and checks the proofs (`LeangrepProofs`). The test driver is built by `lake test`. |
| `lake test` | Runs every Lean test suite. `lake test -- NAME` runs suites whose name starts with NAME. |
| `SRC/scripts/difftest.sh [-v] [FILE...]` | Runs rg and `leangrep` on the same cases and compares. Default: `SRC/scripts/difftest-selftest.sh`, then all of `SRC/LEAN/testdata/diff/*.sh`. |
| `SRC/scripts/lint.sh` | Checks rules 3, the pure-core fence and the CODE/SPEC/PROOF import fence. Must print `lint: ok`. |
| `scripts/bench.sh [--controls] [-n RUNS] [-t SECS] [-g] [-p \| -P N] [CASE...]` | Times rg and `leangrep` on a fixed corpus (`BENCH_DIR`, on the disk), checking every run's output, which is written under `BENCH_RUNS` (a RAM disk, default `/dev/shm/leangrep-bench-UID`; exit 2 if not tmpfs); `--controls` runs the three supplementary rows, `-g` times GNU grep, `-p` profiles, `-P N` sums N profiled runs (TESTING.md section 6). Not a test; Phase 12 records its numbers. |
| `python3 -I scripts/mean-table.py BASE.txt NEW.txt [BASE_LABEL NEW_LABEL]` | Prints the table of means of two `scripts/bench.sh -g -n N` outputs, with geometric means over all cases and over the first 47 (TESTING.md section 6; PLAN.md Phase 18 rule 6). Not a test. |
| `python3 -I scripts/gen-specs-csv.py SRC/LEAN/SPEC specs.csv` | Regenerates `specs.csv` from the PRIMARY docstrings (A-87). Whenever a PRIMARY spec or its docstring changes; then make `SRC/LEAN/SPEC/Challenge/` state the same claims with the same docstrings, by hand (A-91). Both modes also compare the Challenge with the PRIMARY specs and exit 1 on a difference; with `--check` first it writes nothing and exits 1 if `specs.csv` differs too (CI runs it, A-94, A-95). |
| `python3 -I scripts/gen-regex-testdata.py` | Regenerates `testdata/regex/` from `reference/`. Only when the reference changes. |
| `python3 -I scripts/gen-unicode-tables.py` | Regenerates `Leangrep/RegexSyntax/UnicodeTables/` from `reference/` and stamps their hash into `UnicodeTables.lean` (Lake does not track `include_str` files). |
| `scripts/gen-golden.sh [NAME...]` | Rebuilds `tools/oracle` and regenerates `testdata/golden/`. Only when the reference or a corpus changes. |
| `scripts/gen-dfa-testdata.sh` | Copies bstr's serialised DFAs from `reference/` into `testdata/dfa/`. Only when the reference changes. |
| `python3 -I scripts/gen-bstr-fsm.py` | Writes bstr's grapheme DFA as hex text into `Leangrep/Bstr/Unicode/Fsm/` and stamps its hash into `GraphemeBreakFwd.lean`. Only when the reference changes. |
| `scripts/fetch-reference.sh` | Recreates `./reference`. |

The binary is `SRC/LEAN/.lake/build/bin/leangrep`. In the table above and in PLAN.md, PROGRESS.md
and DECISIONS.md, `scripts/…` means `SRC/scripts/…`, `testdata/…` and `c/…` mean `SRC/LEAN/testdata/…`
and `SRC/LEAN/c/…`, `Leangrep/…` means `SRC/LEAN/CODE/Leangrep/…`, `LeangrepProofs/…` means
`SRC/LEAN/PROOF/LeangrepProofs/…`, and `tools/oracle` means `SRC/TOOLS/oracle` (the layout moved
to the VeriApps standard; the older entries keep the old paths).

## Layout

```
SRC/LEAN/                the Lake project: lakefile.lean, lean-toolchain, lake-manifest.json
SRC/LEAN/CODE/           the port: CODE/Leangrep.lean (library root: import every finished module
                         here), CODE/Leangrep/<Crate>/... (one tree per Rust crate, table below),
                         CODE/Main.lean (the executable's entry point)
SRC/LEAN/SPEC/           the named guarantees: SPEC/LeangrepSpec/SPECS_FOR_HUMANS/<Category>/ (PRIMARY),
                         SPEC/LeangrepSpec/SECONDARY_SPECS/, SPEC/LeangrepSpec/Defs/ (the definitions
                         the statements need), dependencies.json and DEPENDENCIES.md (the spec graph)
SRC/LEAN/PROOF/          the proof library: PROOF/LeangrepProofs.lean (root, PLAN.md Phase 13; only
                         PROOF imports it), PROOF/LeangrepProofs/... (one module per port module),
                         PROOF/LeangrepProofs/Specs/ (one proof per spec, same name)
SRC/LEAN/c/              C code: leangrep_os.c, the shim behind Leangrep/Os/IO.lean (A-18),
                         leangrep_memchr.c, libc's memchr and memrchr for Leangrep/Memchr.lean (A-26),
                         and leangrep_teddy.c, Teddy for Leangrep/AhoCorasick/Packed/Teddy.lean (A-77)
SRC/LEAN/Tests/          Lean test code; Tests/Main.lean lists the suites
SRC/LEAN/testdata/       regex/ (generated, committed), golden/, fixtures/, diff/ (differential test
                         case files), dfa/ (serialised DFAs from bstr, binary), rgtest-data/,
                         dfa-corpus.txt
SRC/LEAN/tools/dfaprobe/ P12.12's experiment (not built by default)
SRC/TOOLS/oracle/        Rust helper that produces golden data (TESTING.md section 3)
SRC/TOOLS/SpecGraph.lean the spec dependency graph (AGENTS.md)
SRC/packaging/           the release recipe's scripts (veriapps-build.toml at the root)
SRC/scripts/             fetch-reference, difftest(-selftest), lint, bench, gen-*, *-corpus, ...
SRC/reference/           Rust sources, read-only, not committed
specs.csv                the PRIMARY specs in plain words (VeriLib's "What's verified")
veriapps-build.toml      how VeriLib builds the release (offline, pinned sources only)
```

| Rust crate | Lean module tree | Pure core? |
|---|---|---|
| memchr | `Leangrep.Memchr` (the one module for hot primitives) | yes |
| bstr | `Leangrep.Bstr.*` | yes |
| aho-corasick (the packed Rabin-Karp, PR-9; the noncontiguous NFA and the DFA, P18.6; Teddy, P21.16) | `Leangrep.AhoCorasick.Packed.RabinKarp`, `Leangrep.AhoCorasick.Packed.Teddy`, `Leangrep.AhoCorasick.*` | yes |
| regex-syntax | `Leangrep.RegexSyntax.*` | yes |
| regex-automata | `Leangrep.RegexAutomata.*` | yes |
| grep-matcher | `Leangrep.Matcher`, `Leangrep.Matcher.*` | yes |
| grep-regex | `Leangrep.GrepRegex.*` | yes |
| grep-searcher | `Leangrep.Searcher.*` | yes, except `Searcher.IO` |
| grep-printer | `Leangrep.Printer.*` | yes |
| globset | `Leangrep.Globset`, `Leangrep.Globset.*` | yes |
| ignore | `Leangrep.Ignore`, `Leangrep.Ignore.*` | yes, except `Ignore.IO.*` |
| walkdir | `Leangrep.Walkdir` | no |
| log (the facade, PR-5) | `Leangrep.Log.IO` | no |
| encoding_rs | `Leangrep.EncodingRs`, `Leangrep.EncodingRs.*` | yes |
| encoding_rs_io | `Leangrep.EncodingRsIo` | yes |
| termcolor | `Leangrep.Termcolor` | yes |
| lexopt | `Leangrep.Lexopt` | yes |
| grep-cli | `Leangrep.Cli`, `Leangrep.Cli.*` | no |
| ripgrep core | `Leangrep.Core.*` | no |

## VeriApps conventions

leangrep is published on VeriApps (https://veriapps.org): VeriLib checks every proof, builds the
downloads from `veriapps-build.toml` and issues the certificate whose claims are the Challenge
(`SRC/LEAN/SPEC/Challenge.lean`, A-91: the standard), with `specs.csv` kept alongside it. Every change keeps these
rules:

- Layout: SRC/LEAN is the Lake project with CODE (implementation), SPEC (statements) and PROOF
  (proofs). CODE imports neither SPEC nor PROOF; SPEC imports CODE only.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : LeangrepSpec.<name>` in PROOF
  (`PROOF/LeangrepProofs/Specs/`, namespace `LeangrepProofs`).
- PRIMARY = a property of one of the code's big abstractions (the matcher, the regex engine, globs,
  ignore rules, ...) that a person weighing leangrep against an alternative would check to judge
  whether the implementation is correct (A-87; a judgement, not a position in the graph):
  SRC/LEAN/SPEC/LeangrepSpec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean.
  SECONDARY = every other spec (the parts a PRIMARY spec is built on, internal lemmas, equalities
  between a fast and a plain version, ...): SRC/LEAN/SPEC/LeangrepSpec/SECONDARY_SPECS/<Group>.lean.
  The docstring's marker is the class; SRC/TOOLS/SpecGraph.lean reads it. Regenerate the graph after
  changing proofs.
- Each category folder has a README saying what is proved and what is not (open obligations).
- The Challenge (`SRC/LEAN/SPEC/Challenge/<Category>/<Topic>.lean`, imported by `SPEC/Challenge.lean`) states
  each PRIMARY spec as `theorem <name> : LeangrepSpec.<name> := sorry` under the same docstring: it is the
  standard for the certificate's claims (A-91, A-95), and it is written by hand.
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Security, Privacy, Stability, Correctness. It is kept alongside the
  Challenge for now. The docstrings, the Challenge and specs.csv say the same thing:
  `SRC/scripts/gen-specs-csv.py` writes specs.csv from the docstrings, and its `--check` (in CI) checks both.
  `SRC/TOOLS/specs_csv.py` is the Guide's name for it (`--check`, `--output FILE`), a wrapper.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.

## Code conventions

- **Naming.** A Rust file `src/hir/translate.rs` becomes `Hir/Translate.lean` in its crate's
  tree. Types keep their Rust names (`ClassUnicode`). Functions keep their names in
  lowerCamelCase (`find_at` becomes `findAt`). Namespaces follow the module path.
- **Module header.** Each module starts with a doc comment naming the Rust file it ports and
  any deliberate difference from it.
- **Pure core and IO.** `IO` may appear only under `Leangrep/Core/`, `Leangrep/Cli/`,
  `Leangrep/Walkdir*`, in a file named `IO.lean`, or under an `IO/` directory. Pure-core code
  that needs to read or write is generic over a monad, or works on byte buffers.
- **Forbidden in the pure core:** `opaque`, `@[extern]` (allowed only in
  `Leangrep/Memchr.lean`, with a Lean body, whose C is `c/leangrep_memchr.c`: A-26, in
  `Leangrep/AhoCorasick/Packed/Teddy.lean`, with a Lean body, whose C is `c/leangrep_teddy.c`: A-77,
  and in `Leangrep/Os/IO.lean`, whose C is `c/leangrep_os.c`: A-18), `@[implemented_by]`, `unsafe`.
- **Allowed:** `partial def` only for a definition `scripts/partial-allowed.txt` lists (PLAN.md
  Phase 19, A-41; `scripts/lint.sh` checks it). Every other definition is total (structural,
  `termination_by`, or `partial_fixpoint`), and a definition made total stays total. Theorems about the port are written only in `LeangrepProofs`, by Phase 13 tasks,
  under that phase's rules; a port module holds only the termination proofs of its own
  definitions (and a `private` lemma they need).
- **Panics.** `panic!` and `unreachable!` only for a real invariant, with a trailing comment
  `-- unreachable: <why>`. Lint rejects any other.
- **Data.** Haystacks and output are `ByteArray`; patterns and paths are `String` (D-008).
  Errors are `Except` values, not exceptions, in the pure core.
- **Boundaries.** Each crate's `Api.lean` is its contract (PLAN.md Phase 1). The crate's last
  task defines `api : Api` from the real functions.
- **Big tables** are embedded text decoded at first use, never large literals (D-007).
- **Tests.** One suite per area in `Tests/`, registered in `Tests/Main.lean`, named as PLAN.md
  names it. Port Rust tests literally and keep their names (TESTING.md).

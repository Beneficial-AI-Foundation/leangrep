# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status (2026-12-09, session 490):** the `leangrep` binary searches files and directories like
`rg -j1 --no-mmap` for the 91 core and later-tier flags of SCOPE.md, including UTF-16 BOM transcoding and file names
and arguments that are not valid UTF-8. The 13 skip-tier flags (PCRE2, `--encoding`, `-z`, `--pre`,
`--one-file-system`, hyperlinks, `--generate`) are recognised and rejected, except `--hyperlink-format` with an empty
value or `none`, which is accepted and changes nothing. Checked against rg 15.2.0: all 2,903 differential test cases
of `SRC/scripts/difftest.sh` give the same output and exit code, and all 333 of ripgrep's `rgtest!` cases are
accounted for (TESTING.md section 5: 300 ported, 33 not applicable). It runs the same regex engines as rg (the lazy
DFA, the PikeVM, the prefilters, Teddy) and is single-threaded: on the benchmark corpus a search takes about 2.2
times rg's time (geometric mean over 54 cases, PROGRESS.md session 487; `BENCHMARK.md` is an earlier, fuller table).
Performance work goes on in PLAN.md Phase 21. What is proved is in `specs.csv`: 7 PRIMARY specs about the regex
engine, line matching, globs and ignore rules, on 64 SECONDARY ones (DECISIONS.md A-87, A-88). PROGRESS.md has the state
after each session.

The goal is a Lean 4 executable whose output matches `rg` for the features in scope, written
in Lean, with the regex, glob and gitignore core kept free of IO so it can be verified. Three small C files sit
beside it in `SRC/LEAN/c/`: `leangrep_os.c`, the OS shim that lists, opens and `stat`s files by their bytes
(DECISIONS.md A-18); `leangrep_memchr.c`, libc's `memchr` and `memrchr` (A-26); and `leangrep_teddy.c`, the Teddy
search for many fixed texts at once (A-77). `memchr`, `memrchr` and Teddy also have Lean definitions, which the
proofs are about; the C of all three files is trusted, not verified.

- `PLAN.md`: survey of the Rust code, phases, tasks.
- `SCOPE.md`: which rg flags are in scope.
- `DECISIONS.md`: decisions and open questions.
- `PORT_MAP.md`: Rust file to Lean module, with status.
- `TESTING.md`: how it is tested.
- `PROGRESS.md`: session log.
- `CLAUDE.md`: working rules for each session.

```
SRC/scripts/fetch-reference.sh   # fetch the Rust sources into SRC/reference (not committed)
cd SRC/LEAN && lake build        # the port (CODE), the specs (SPEC), the proofs (PROOF), the binary
cd SRC/LEAN && lake test         # the Lean test suites
SRC/scripts/difftest.sh          # compare with real rg 15.2.0
SRC/scripts/bench.sh             # time both on a fixed corpus (not a test)
```

## Layout and what is proved

The repository follows the VeriApps layout: `SRC/LEAN` is the Lake project, with the port in
`CODE/`, the named guarantees in `SPEC/` and their proofs in `PROOF/` (CLAUDE.md "Layout" and
"VeriApps conventions"). `specs.csv` lists, in plain words, the guarantees users see (the PRIMARY
specs: properties of leangrep's big abstractions, DECISIONS.md A-87); `SRC/LEAN/SPEC/DEPENDENCIES.md` shows how the specs depend on each other, and each folder
`SRC/LEAN/SPEC/LeangrepSpec/SPECS_FOR_HUMANS/<Category>/README.md` says what is proved there and
what is not. `veriapps-build.toml` is how VeriLib builds the release binaries (Linux x86_64 and
macOS on Apple silicon), offline and reproducibly.

leangrep is licensed MIT (`LICENSE`, which also carries the notices of the upstream projects it is ported from, the
Unicode data license of its Unicode tables, and the credit to lean-regex for the structure of some proofs).
ripgrep and the regex crates are by Andrew Gallant and contributors, licensed MIT or
Unlicense (ripgrep) and MIT or Apache-2.0 (regex). `SRC/LEAN/testdata/regex/` is converted from the
regex crate's test data. `SRC/LEAN/testdata/dfa/` holds serialised DFAs copied from bstr (by Andrew
Gallant, MIT or Apache-2.0).

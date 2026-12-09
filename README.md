# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status (2026-11-20, P12.2):** the core tier works (PLAN.md Phases 1 to 10R)
and so does every later-tier feature of SCOPE.md (Phase 11, P11.1 to P11.15): the `leangrep`
binary searches files and directories like `rg -j1 --no-mmap` for the 91 core and later flags,
including UTF-16 BOM transcoding and file names and arguments that are not valid UTF-8, checked
against rg 15.2.0 by `scripts/difftest.sh`. The 13 skip-tier flags (PCRE2, `--encoding`, `-z`,
`--pre`, `--one-file-system`, hyperlinks, `--generate`) are recognised and rejected, except
`--hyperlink-format` with an empty value or `none`, which is accepted and changes nothing. The reverse
NFA and the DFA engines are ported (Phases 14 to 16). All 333 of ripgrep's `rgtest!` cases are
accounted for (TESTING.md section 5): 300 ported, 33 not applicable, 0 waiting. Phase 11 is done.
Phase 12 (performance) has started: on a 15.6 MB corpus a search takes 160 to 1,200 times rg's
time (P12.1, `scripts/bench.sh`), and PLAN.md lists the tasks its profiles call for. P12.2 made
printing linear in the output (`-n -v` over 15.6 MB: 180 s before, 6.2 s after). Phase 12 is
done as far as planned (session 148); the next phase is the lazy DFA rg searches with (PLAN.md
Phase 17, planned in session 149). PROGRESS.md has the state after each session.

The goal is a Lean 4 executable whose output matches `rg` for the features in scope, written
in Lean (the one C file is `SRC/LEAN/c/leangrep_os.c`, the OS shim of DECISIONS.md A-18), with the regex, glob and gitignore core kept free of IO so it can be
verified later.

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

ripgrep and the regex crates are by Andrew Gallant and contributors, licensed MIT or
Unlicense (ripgrep) and MIT or Apache-2.0 (regex). `SRC/LEAN/testdata/regex/` is converted from the
regex crate's test data. `SRC/LEAN/testdata/dfa/` holds serialised DFAs copied from bstr (by Andrew
Gallant, MIT or Apache-2.0).

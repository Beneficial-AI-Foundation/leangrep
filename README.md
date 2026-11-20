# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status (2026-11-19, session 109):** the core tier works (PLAN.md Phases 1 to 10R) and so does
every later-tier flag of SCOPE.md (Phase 11, P11.1 to P11.13): the `leangrep` binary searches
files and directories like `rg -j1 --no-mmap` for the 91 core and later flags, checked against
rg 15.2.0 by `scripts/difftest.sh`. The 13 skip-tier flags (PCRE2, `--encoding`, `-z`, `--pre`,
`--one-file-system`, hyperlinks, `--generate`) are recognised and rejected. The reverse NFA and
the DFA engines are ported (Phases 14 to 16). All 333 of ripgrep's `rgtest!` cases are accounted
for (TESTING.md section 5): 295 ported, 34 not applicable, 4 waiting. What is left in Phase 11:
UTF-16 BOM transcoding (P11.14a, P11.14b, specified in session 110) and file names and
arguments that are not valid UTF-8 (P11.15a to P11.15d, waiting for the user's answer to
DECISIONS.md Q-16 on FFI). Then Phase 12 (performance). PROGRESS.md has the state after each
session.

The goal is a Lean 4 executable whose output matches `rg` for the features in scope, written
in pure Lean (no FFI), with the regex, glob and gitignore core kept free of IO so it can be
verified later.

- `PLAN.md`: survey of the Rust code, phases, tasks.
- `SCOPE.md`: which rg flags are in scope.
- `DECISIONS.md`: decisions and open questions.
- `PORT_MAP.md`: Rust file to Lean module, with status.
- `TESTING.md`: how it is tested.
- `PROGRESS.md`: session log.
- `CLAUDE.md`: working rules for each session.

```
scripts/fetch-reference.sh   # fetch the Rust sources into ./reference (not committed)
lake build
lake test
scripts/difftest.sh          # compare with real rg 15.2.0
```

ripgrep and the regex crates are by Andrew Gallant and contributors, licensed MIT or
Unlicense (ripgrep) and MIT or Apache-2.0 (regex). `testdata/regex/` is converted from the
regex crate's test data. `testdata/dfa/` holds serialised DFAs copied from bstr (by Andrew
Gallant, MIT or Apache-2.0).

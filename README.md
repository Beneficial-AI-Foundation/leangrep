# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status (2026-11-19, session 101):** the core tier works (PLAN.md Phases 1 to 10R): the
`leangrep` binary searches files and directories like `rg -j1 --no-mmap` for the flags
SCOPE.md lists as core, checked against rg 15.2.0 by `scripts/difftest.sh`. The reverse NFA
and the DFA engines are ported (Phases 14 to 16). Later-tier flags are being added (Phase 11,
done up to P11.8b: the search options, `-U`/`--multiline` with its printer, `--stats` and
`--json`). Next: the walker, filter, input, configuration and diagnostic flags, planned in
session 102 as P11.9a to P11.13, several of which can run at the same time (PLAN.md
"Parallelism"). PROGRESS.md has the state after each session.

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

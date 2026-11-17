# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status: planning done, nothing ported yet.** The `leangrep` binary is a stub.

The goal is a Lean 4 executable whose output matches `rg` for the features in scope, written
in pure Lean (no FFI), with the regex, glob and gitignore core kept free of IO so it can be
verified later.

- `PLAN.md`: survey of the Rust code, phases, tasks.
- `SCOPE.md`: which rg flags are in scope (pending review).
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
regex crate's test data.

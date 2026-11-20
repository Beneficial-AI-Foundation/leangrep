# leangrep

A port of [ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4.

**Status (2026-11-20, merge of P11.14 and P11.15):** the core tier works (PLAN.md Phases 1 to 10R)
and so does every later-tier feature of SCOPE.md (Phase 11, P11.1 to P11.15): the `leangrep`
binary searches files and directories like `rg -j1 --no-mmap` for the 91 core and later flags,
including UTF-16 BOM transcoding and file names and arguments that are not valid UTF-8, checked
against rg 15.2.0 by `scripts/difftest.sh`. The 13 skip-tier flags (PCRE2, `--encoding`, `-z`,
`--pre`, `--one-file-system`, hyperlinks, `--generate`) are recognised and rejected. The reverse
NFA and the DFA engines are ported (Phases 14 to 16). All 333 of ripgrep's `rgtest!` cases are
accounted for (TESTING.md section 5): 299 ported, 34 not applicable, 0 waiting. Phase 11 is done;
Phase 12 (performance) is next. PROGRESS.md has the state after each session.

The goal is a Lean 4 executable whose output matches `rg` for the features in scope, written
in Lean (the one C file is `c/leangrep_os.c`, the OS shim of DECISIONS.md A-18), with the regex, glob and gitignore core kept free of IO so it can be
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

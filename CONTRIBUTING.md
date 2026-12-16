# Contributing to leangrep

Thanks for your interest in contributing. leangrep is a port of
[ripgrep](https://github.com/BurntSushi/ripgrep) 15.2.0 from Rust to Lean 4, with
the regex, glob and gitignore core kept free of `IO` so it can be verified. This
guide covers how to build it, the standards we hold code to, and how to send a
change. It follows the shared contribution standard used across the
[Beneficial AI Foundation](https://github.com/Beneficial-AI-Foundation) Lean projects.

## Prerequisites

Install [`elan`](https://github.com/leanprover/elan), the Lean toolchain manager.
It reads `SRC/LEAN/lean-toolchain` and fetches the exact Lean/Lake version this project
uses, so you don't install Lean by hand:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

You also need a C compiler: the lakefile builds two small shims
(`SRC/LEAN/c/leangrep_os.c`, the OS interface, and `SRC/LEAN/c/leangrep_memchr.c`) with the system
`cc`.

> **Platforms.** leangrep behaves like `rg -j1 --no-mmap` on Linux (`DECISIONS.md` D-014,
> `SCOPE.md`), where CI runs. Releases are also built for macOS (Apple silicon) and Windows
> (x86_64), which has its own OS shim, `SRC/LEAN/c/leangrep_os_windows.c`. On Windows the C files
> need a `cc` with the MinGW-w64 headers (an MSYS2 CLANG64 shell has one); the release build
> (`SRC/packaging/windows/release.ps1`) uses Lean's own clang. `lake test` and `difftest.sh` need
> Linux; `SRC/packaging/windows/test_windows.py` checks the Windows program.

## Building

```sh
SRC/scripts/fetch-reference.sh   # fetch the Rust sources into SRC/reference (not committed; for difftest)
cd SRC/LEAN && lake build    # the port, the specs, the proof library and the leangrep binary
```

The binary lands at `SRC/LEAN/.lake/build/bin/leangrep`.

## Testing

```sh
cd SRC/LEAN && lake test     # every Lean test suite (unit tests and the regex TOML suite)
SRC/scripts/lint.sh          # mechanical house-rule checks; must print `lint: ok`
SRC/scripts/difftest.sh      # compare output against real rg 15.2.0 (needs rg installed)
```

`lake test -- NAME` runs suites whose name starts with `NAME`. CI runs `lake build`,
`lake test` and `scripts/lint.sh` on Linux for every push and pull request (see
`.github/workflows/ci.yml`). `scripts/difftest.sh` and `scripts/bench.sh` need an
external `rg` and reference sources and are run locally rather than in CI.

## Proof discipline

The regex, glob and gitignore core is kept pure (no `IO`) so it can be verified, and
`scripts/lint.sh` enforces the coding rules — the build is not green until it prints
`lint: ok`:

- **No `sorry`** in committed code, and no `panic!`/`unreachable!` used as a
  placeholder (each needs a `-- unreachable: <why>` comment).
- The pure core may not use `IO`, `unsafe` or `implemented_by`; `@[extern]` and
  `opaque` are confined to the two FFI modules.
- The proof library `LeangrepProofs` forbids `admit`, `native_decide`, `bv_decide`,
  `partial`, `opaque`, `unsafe` and `implemented_by`, and nothing outside it may
  import it.

See `CLAUDE.md` for the full house rules and `PLAN.md`/`PORT_MAP.md` for the layout.

## Submitting a change

1. **Branch** off `main` (or fork the repository).
2. Keep each pull request focused, and add or update a test for behaviour you change.
3. Make sure `lake build`, `lake test` and `scripts/lint.sh` pass, and that CI is green.
4. Write a clear PR description: what changed, why, and how you verified it.
5. By contributing, you agree your contribution is licensed under this repository's
   license, and you certify the
   [Developer Certificate of Origin](https://developercertificate.org/) — add a
   `Signed-off-by: Your Name <you@example.com>` line to your commits (`git commit -s`).

## Reporting issues

Open a GitHub issue with a clear title, what you expected, what happened, and the
smallest pattern and input that reproduces it (ideally with how real `rg` behaves on
the same input). Security-sensitive reports can be sent privately to
**support@beneficialaifoundation.org** instead of a public issue.

## Code of conduct

Be respectful and constructive. Harassment or abuse is not tolerated. Maintainers may
remove comments, commits or contributions that don't meet this standard.

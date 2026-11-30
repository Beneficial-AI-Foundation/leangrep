import Lake

open System Lake DSL

/-!
The build, as `lakefile.toml` had it (P11.15b turned it into this file because the TOML format
cannot build C, D-028), plus the two C files of the port: `c/leangrep_os.c`, the C side of
`Leangrep/Os/IO.lean` (DECISIONS.md A-18), and `c/leangrep_memchr.c`, the C side of
`Memchr.memchr` and `Memchr.memrchr` (P13.12, A-26). They are built with the system C compiler
(`cc`, with libc headers: the toolchain's own clang has none, D-028) and linked into every
executable by the `extern_lib`s.
-/

package leangrep where
  testDriver := "leangrep_test"
  version := v!"0.1.0"

-- The port itself. Module layout: CLAUDE.md and PORT_MAP.md.
lean_lib Leangrep

-- Test code (unit tests and the regex TOML suite). Run with `lake test`.
lean_lib Tests where globs := #[`Tests.+]

-- Proofs about the port (PLAN.md Phase 13, DECISIONS.md D-020). Nothing imports it: `leangrep`
-- and the tests are built without it. A default target, so that `lake build` checks the proofs.
@[default_target] lean_lib LeangrepProofs

@[default_target] lean_exe leangrep where root := `Main

-- Not a default target: `lake test` builds it (`testDriver`). As a default target, probe-lean
-- (verilib's atomizer) would import `Tests.Main`, which `lean_lib Tests` also owns, and its
-- `main` next to `Main`'s: both fail probe-lean's checks.
lean_exe leangrep_test where root := `Tests.Main

target leangrep_os.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leangrep_os.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "leangrep_os.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2"] "cc"

extern_lib leangrep_os pkg := do
  let o ← leangrep_os.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leangrep_os") #[o]

-- `c/leangrep_memchr.c`: libc's memchr and memrchr behind `Memchr.memchr` and `Memchr.memrchr`
-- (P13.12, DECISIONS.md A-26). Built like the file above.
target leangrep_memchr.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leangrep_memchr.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "leangrep_memchr.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2"] "cc"

extern_lib leangrep_memchr pkg := do
  let o ← leangrep_memchr.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leangrep_memchr") #[o]

-- P12.12's experiment: not built by default, not part of the port.
lean_exe dfa_probe where root := `DfaProbe; srcDir := "tools/dfaprobe"

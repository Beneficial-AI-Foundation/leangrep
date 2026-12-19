import Lake

open System Lake DSL

/-!
The build of `SRC/LEAN`, the Lake project of the repository, as `lakefile.toml` had it (P11.15b turned it into this file because the TOML format
cannot build C, D-028), plus the three C files of the port: `c/leangrep_os.c`, the C side of
`Leangrep/Os/IO.lean` (DECISIONS.md A-18), `c/leangrep_memchr.c`, the C side of
`Memchr.memchr` and `Memchr.memrchr` (P13.12, A-26), and `c/leangrep_teddy.c`, the C side of
`Teddy.find` (P21.16, A-77). They are built with the system C compiler
(`cc`, with libc headers: the toolchain's own clang has none, D-028) and linked into every
executable by the `extern_lib`s, without debug information and with the build folder mapped to
`/build`, so that the release binary does not depend on where it was built.
-/

package leangrep where
  testDriver := "leangrep_test"
  version := v!"0.1.0-poc.2.3"

-- The standard VeriApps layout (AGENTS.md): this folder is the Lake project, with three layers.
-- CODE: the port itself (module layout: CLAUDE.md and PORT_MAP.md). It imports neither SPEC
-- nor PROOF, and the `leangrep` executable is built from it alone.
@[default_target] lean_lib CODE where
  roots := #[`CODE.Leangrep]
  globs := #[.andSubmodules `CODE.Leangrep]

-- SPEC: the named guarantees (`def <name> : Prop`) and the definitions used only to state
-- them. It imports CODE only.
@[default_target] lean_lib SPEC where
  roots := #[`SPEC.LeangrepSpec]
  globs := #[.andSubmodules `SPEC.LeangrepSpec]

-- PROOF: proofs about the port (PLAN.md Phase 13, DECISIONS.md D-020). Nothing in CODE or the
-- tests imports it, so a proof never changes the binary. A default target, so that `lake build`
-- checks the proofs.
@[default_target] lean_lib PROOF where
  roots := #[`PROOF.LeangrepProofs]
  globs := #[.andSubmodules `PROOF.LeangrepProofs]

-- Test code (unit tests and the regex TOML suite). Run with `lake test` from this folder.
lean_lib Tests where globs := #[`Tests.+]

@[default_target] lean_exe leangrep where root := `CODE.Main

-- Not a default target: `lake test` builds it (`testDriver`). As a default target, probe-lean
-- (verilib's atomizer) would import `Tests.Main`, which `lean_lib Tests` also owns, and its
-- `main` next to `Main`'s: both fail probe-lean's checks.
lean_exe leangrep_test where root := `Tests.Main

target leangrep_os.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leangrep_os.o"
  -- Windows has its own: the same functions over the Win32 API.
  let srcJob ← inputTextFile <| pkg.dir / "c" / (if Platform.isWindows then "leangrep_os_windows.c" else "leangrep_os.c")
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, s!"-ffile-prefix-map={pkg.dir}=/build"]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2", "-g0"] "cc"

extern_lib leangrep_os pkg := do
  let o ← leangrep_os.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leangrep_os") #[o]

-- `c/leangrep_memchr.c`: libc's memchr and memrchr behind `Memchr.memchr` and `Memchr.memrchr`
-- (P13.12, DECISIONS.md A-26). Built like the file above.
target leangrep_memchr.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leangrep_memchr.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "leangrep_memchr.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, s!"-ffile-prefix-map={pkg.dir}=/build"]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2", "-g0"] "cc"

extern_lib leangrep_memchr pkg := do
  let o ← leangrep_memchr.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leangrep_memchr") #[o]

-- `c/leangrep_teddy.c`: Teddy behind `Teddy.find` (P21.16, DECISIONS.md A-77). Built like the files
-- above, plus `-DNDEBUG` (as Lean builds its own C: `lean.h`'s accessors assert their object's kind,
-- once a candidate here); its vector code is x86-64 only, under `#if` and `target` attributes, so no
-- `-m` flag.
target leangrep_teddy.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "leangrep_teddy.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "leangrep_teddy.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, s!"-ffile-prefix-map={pkg.dir}=/build"]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2", "-g0", "-DNDEBUG"] "cc"

extern_lib leangrep_teddy pkg := do
  let o ← leangrep_teddy.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leangrep_teddy") #[o]

-- P12.12's experiment: not built by default, not part of the port.
lean_exe dfa_probe where root := `DfaProbe; srcDir := "tools/dfaprobe"

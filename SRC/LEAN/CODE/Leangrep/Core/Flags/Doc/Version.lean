/-!
Port of `ripgrep/crates/core/flags/doc/version.rs`: the version strings.

Deliberate differences from the Rust (D-015, A-3: our own `--version` text):

- The program is `leangrep`, its version is the Lake package version, and the text names the
  ripgrep release it ports. There is no git revision.
- No SIMD lines: `compile_cpu_features` and `runtime_cpu_features` are not ported (the port
  uses no SIMD). No PCRE2 (skip tier), so `features` is always `-pcre2` and `generate_pcre2`
  always reports it unavailable.
-/
namespace Leangrep.Core.Flags.Doc.Version

/-- `generate_digits`: the version. Keep in step with `lakefile.lean` and the VeriApps release tag
(A-93): the offline release build does not see the tag. `SRC/packaging/check_version.py`, which CI
runs, fails if the two differ. -/
def generateDigits : String := "0.1.0-poc.2.3"

/-- `generate_short`. -/
def generateShort : String := s!"leangrep {generateDigits} (port of ripgrep 15.2.0)"

/-- `generate_pcre2`: the text, and whether PCRE2 is available. -/
def generatePcre2 : String × Bool :=
  ("PCRE2 is not available in this build of leangrep.\n", false)

/-- `generate_long`. -/
def generateLong : String :=
  s!"{generateShort}\n\nfeatures:-pcre2\n\n{generatePcre2.1}"

end Leangrep.Core.Flags.Doc.Version

import Leangrep.GrepRegex
import Leangrep.Printer

/-!
Port of `ripgrep/crates/core/search.rs`, so far only the two types `HiArgs` builds
(`PatternMatcher`, `Printer`); the search worker comes with P9.5.

Deliberate differences from the Rust:

- `PatternMatcher` has one variant (PCRE2 is out of scope), so it is the Rust regex matcher.
- `Printer` has no `JSON` variant until P11.8. Rust's writer parameter `W` is gone: a printer
  owns its `Output` (D-005).
-/
namespace Leangrep.Core

/-- `PatternMatcher`: only `RustRegex`. -/
abbrev PatternMatcher := GrepRegex.RegexMatcher

/-- `Printer`: the printer for the search mode. -/
inductive Printer where
  | standard (p : Leangrep.Printer.Standard)
  | summary (p : Leangrep.Printer.Summary)
  deriving Inhabited

end Leangrep.Core

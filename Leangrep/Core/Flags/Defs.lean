import Leangrep.Core.Flags

/-!
Port of `ripgrep/crates/core/flags/defs.rs`: every flag, as a `Flag` value, and `FLAGS`.

Deliberate differences from the Rust:

- Each Rust unit struct and its `impl Flag` is one `def` of type `Flag`, named after the
  struct in lowerCamelCase (`IgnoreCase` is `ignoreCase`), in Rust's file order.
- `doc_long` is not ported (D-015). The `#[test]` functions are in `Tests/Flags.lean`.
- Rust asserts `v.unwrap_switch()` in the `update` of a switch with no negation; the parser
  never gives such a flag `switch false`, so here the value is ignored.
- `convert::string` is gone: values are already `String` (D-008), so a pattern that is not
  valid UTF-8 cannot reach `update`.

P9.2 ports `-e -f -s -F -i -v -n -N -x -S -w`; P9.3 adds the rest of the core tier.
(`-f` is later-tier, but `test_regexp` needs it; its update is two lines.)
-/
namespace Leangrep.Core.Flags.Defs
open Leangrep.Core.Flags

/-- `-s, --case-sensitive` -/
def caseSensitive : Flag where
  isSwitch := true
  nameShort := some 's'
  nameLong := "case-sensitive"
  docCategory := .search
  docShort := "Search case sensitively (default)."
  update _ args := .ok { args with case := .sensitive }

/-- `-f, --file` -/
def file : Flag where
  isSwitch := false
  nameShort := some 'f'
  nameLong := "file"
  docVariable := some "PATTERNFILE"
  docCategory := .input
  docShort := "Search for patterns from the given file."
  update v args := .ok { args with patterns := args.patterns.push (.file v.unwrapValue) }

/-- `-F, --fixed-strings` -/
def fixedStrings : Flag where
  isSwitch := true
  nameShort := some 'F'
  nameLong := "fixed-strings"
  nameNegated := some "no-fixed-strings"
  docCategory := .search
  docShort := "Treat all patterns as literals."
  update v args := .ok { args with fixedStrings := v.unwrapSwitch }

/-- `-i, --ignore-case` -/
def ignoreCase : Flag where
  isSwitch := true
  nameShort := some 'i'
  nameLong := "ignore-case"
  docCategory := .search
  docShort := "Case insensitive search."
  update _ args := .ok { args with case := .insensitive }

/-- `-v, --invert-match` -/
def invertMatch : Flag where
  isSwitch := true
  nameShort := some 'v'
  nameLong := "invert-match"
  nameNegated := some "no-invert-match"
  docCategory := .search
  docShort := "Invert matching."
  update v args := .ok { args with invertMatch := v.unwrapSwitch }

/-- `-n, --line-number` -/
def lineNumber : Flag where
  isSwitch := true
  nameShort := some 'n'
  nameLong := "line-number"
  docCategory := .output
  docShort := "Show line numbers."
  update _ args := .ok { args with lineNumber := some true }

/-- `-N, --no-line-number` -/
def lineNumberNo : Flag where
  isSwitch := true
  nameShort := some 'N'
  nameLong := "no-line-number"
  docCategory := .output
  docShort := "Suppress line numbers."
  update _ args := .ok { args with lineNumber := some false }

/-- `-x, --line-regexp` -/
def lineRegexp : Flag where
  isSwitch := true
  nameShort := some 'x'
  nameLong := "line-regexp"
  docCategory := .search
  docShort := "Show matches surrounded by line boundaries."
  update _ args := .ok { args with boundary := some .line }

/-- `-e, --regexp` -/
def regexp : Flag where
  isSwitch := false
  nameShort := some 'e'
  nameLong := "regexp"
  docVariable := some "PATTERN"
  docCategory := .input
  docShort := "A pattern to search for."
  update v args := .ok { args with patterns := args.patterns.push (.regexp v.unwrapValue) }

/-- `-S, --smart-case` -/
def smartCase : Flag where
  isSwitch := true
  nameShort := some 'S'
  nameLong := "smart-case"
  docCategory := .search
  docShort := "Smart case search."
  update _ args := .ok { args with case := .smart }

/-- `-w, --word-regexp` -/
def wordRegexp : Flag where
  isSwitch := true
  nameShort := some 'w'
  nameLong := "word-regexp"
  docCategory := .search
  docShort := "Show matches surrounded by word boundaries."
  update _ args := .ok { args with boundary := some .word }

/-- `FLAGS`, in Rust's order: `-e` and `-f` first, then alphabetical by struct name. -/
def FLAGS : Array Flag := #[
  regexp,
  file,
  caseSensitive,
  fixedStrings,
  ignoreCase,
  invertMatch,
  lineNumber,
  lineNumberNo,
  lineRegexp,
  smartCase,
  wordRegexp
]

end Leangrep.Core.Flags.Defs

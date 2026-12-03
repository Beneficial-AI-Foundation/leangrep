import CODE.Leangrep.Matcher

/-!
The contract of the grep-regex port (PLAN.md Phase 1): the matcher configuration with Rust's
defaults, and `Api`, whose fields are the builder functions. Task P4.3 defines
`GrepRegex.api : Api RegexMatcher Error`.

`Config` is Rust's crate-private `config::Config`, set through `RegexMatcherBuilder`'s
setters; its `Default` impl is what `RegexMatcherBuilder::new` uses. ripgrep's command-line
defaults (for example the `\n` line terminator) are applied by the CLI (P9).

`Api` takes the types later tasks define as parameters (D-021): the matcher (`RegexMatcher`,
P4.3) and the error (`Error`, P4.2).
-/
namespace Leangrep.GrepRegex

/-- The options of `RegexMatcherBuilder`, with Rust's defaults. -/
structure Config where
  /-- `i` -/
  caseInsensitive : Bool := false
  /-- Case-insensitive unless the pattern has an uppercase literal. -/
  caseSmart : Bool := false
  /-- `m` -/
  multiLine : Bool := false
  /-- `s` -/
  dotMatchesNewLine : Bool := false
  /-- `U` -/
  swapGreed : Bool := false
  /-- `x` -/
  ignoreWhitespace : Bool := false
  /-- `u` -/
  unicode : Bool := true
  /-- Accept octal escapes. -/
  octal : Bool := false
  /-- Size limit of the compiled regex, in bytes. -/
  sizeLimit : Nat := 100 * (1 <<< 20)
  /-- Lazy DFA cache size (accepted and ignored: no lazy DFA, D-006). -/
  dfaSizeLimit : Nat := 1000 * (1 <<< 20)
  /-- Maximum nesting depth of the pattern. -/
  nestLimit : UInt32 := 250
  /-- If set, matches never contain it: it is stripped from the pattern, or the build fails. -/
  lineTerminator : Option Matcher.LineTerminator := none
  /-- A byte the pattern may not contain (the build fails). -/
  ban : Option UInt8 := none
  /-- `R`: `^` and `$` treat `\r\n` as a line end. -/
  crlf : Bool := false
  /-- `-w`: match only at word boundaries. -/
  word : Bool := false
  /-- `-F`: patterns are literals. -/
  fixedStrings : Bool := false
  /-- `-x`: match only whole lines. -/
  wholeLine : Bool := false
  deriving BEq, Repr, Inhabited

/-- The builder functions of grep-regex. -/
structure Api (RegexMatcher Error : Type) where
  /-- `RegexMatcherBuilder::build`: one pattern. -/
  build : Config → String → Except Error RegexMatcher
  /-- `RegexMatcherBuilder::build_many`: an alternation of the patterns. -/
  buildMany : Config → Array String → Except Error RegexMatcher

end Leangrep.GrepRegex

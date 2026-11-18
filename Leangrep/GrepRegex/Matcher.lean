import Leangrep.GrepRegex.Config
import Leangrep.Matcher

/-!
Port of `ripgrep/crates/regex/src/matcher.rs`: `RegexMatcherBuilder`, `RegexMatcher` and
`RegexCaptures`, with the `Matcher` and `Captures` instances.

Deliberate differences from Rust:
- The builder's setters that only assign one field of `Config` are not ported: set the field
  (`{ b with config.word := true }`). `line_terminator` (it wraps the byte) and `crlf` (it sets
  two fields) are ported.
- No `fast_line_regex`: inner-literal extraction (`literal.rs`) is Phase 12 (D-013), and Rust
  builds none for most patterns either. So `find_candidate_line` always takes Rust's `None`
  branch, which is `Matcher`'s default (a confirmed match from `shortest_match`).
- `try_find_iter` is not overridden: Rust's override is only faster (`Matcher.lean` header).
- The `log::trace!` call is dropped.
-/
namespace Leangrep.GrepRegex

open Leangrep.Matcher (ByteSet LineTerminator Match NoError)
open Leangrep.RegexAutomata (Input PatternID)

/-- An implementation of `Matcher` on the `meta` regex. -/
structure RegexMatcher where
  /-- The configuration, with the line terminator the configured HIR supports. -/
  config : Config
  regex : RegexAutomata.Meta.Regex
  /-- Bytes that never appear in a match. -/
  nonMatchingBytes : ByteSet
  deriving Inhabited

/-- The capture groups of a match; group 0 is the overall match. -/
structure RegexCaptures where
  caps : RegexAutomata.Util.Captures

/-- A builder of `RegexMatcher`s. -/
structure RegexMatcherBuilder where
  config : Config := {}

namespace RegexMatcherBuilder

def new : RegexMatcherBuilder := {}

/-- `build_many`: a matcher for the alternation of the patterns. -/
def buildMany (self : RegexMatcherBuilder) (patterns : Array String) :
    Except Error RegexMatcher := do
  let mut chir ← self.config.buildMany patterns
  -- `whole_line` is a strict subset of `word`.
  if chir.config.wholeLine then chir := chir.intoWholeLine
  else if chir.config.word then chir := chir.intoWord
  let regex ← chir.toRegex
  -- ponytail: no `fast_line_regex` (InnerLiterals), add with literal.rs in Phase 12.
  -- The configured HIR may not support the line terminator.
  let config := { self.config with lineTerminator := chir.lineTerminator }
  return { config, regex, nonMatchingBytes := chir.nonMatchingBytes }

def build (self : RegexMatcherBuilder) (pattern : String) : Except Error RegexMatcher :=
  self.buildMany #[pattern]

/-- `build_literals`: the same as `build_many` (as in Rust). -/
def buildLiterals (self : RegexMatcherBuilder) (literals : Array String) :
    Except Error RegexMatcher :=
  self.buildMany literals

/-- `line_terminator`: a one-byte line terminator, or none. -/
def lineTerminator (self : RegexMatcherBuilder) (lineTerm : Option UInt8) : RegexMatcherBuilder :=
  { self with config.lineTerminator := lineTerm.map .byte }

/-- `crlf`: the line terminator is `\r\n` (or none when off), and `^`/`$` use CRLF mode. -/
def crlf (self : RegexMatcherBuilder) (yes : Bool) : RegexMatcherBuilder :=
  { self with config.lineTerminator := if yes then some .crlf else none, config.crlf := yes }

end RegexMatcherBuilder

namespace RegexMatcher

def new (pattern : String) : Except Error RegexMatcher := RegexMatcherBuilder.new.build pattern

/-- `new_line_matcher`: with the line terminator `\n`. -/
def newLineMatcher (pattern : String) : Except Error RegexMatcher :=
  (RegexMatcherBuilder.new.lineTerminator (some '\n'.toUInt8)).build pattern

private def input (haystack : ByteArray) (pos : Nat) : Input := (Input.new haystack).setRange pos

end RegexMatcher

instance : Matcher.Captures RegexCaptures where
  len c := c.caps.groupInfo.allGroupLen
  get c i := (c.caps.getGroup i).map fun s => Match.new s.start s.end

instance : Matcher RegexMatcher RegexCaptures NoError where
  findAt m haystack pos :=
    .ok ((m.regex.find (RegexMatcher.input haystack pos)).map fun x => Match.new x.start x.end)
  newCaptures m := .ok ⟨m.regex.createCaptures⟩
  captureCount m := m.regex.capturesLen
  captureIndex m name := m.regex.groupInfo.toIndex PatternID.ZERO name
  capturesAt m haystack pos caps :=
    let c := m.regex.searchCaptures (RegexMatcher.input haystack pos) caps.caps
    .ok (⟨c⟩, c.isMatch)
  shortestMatchAt m haystack pos :=
    .ok ((m.regex.searchHalf (RegexMatcher.input haystack pos)).map (·.offset))
  nonMatchingBytes m := some m.nonMatchingBytes
  lineTerminator m := m.config.lineTerminator

end Leangrep.GrepRegex

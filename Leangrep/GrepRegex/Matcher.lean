import Leangrep.GrepRegex.Config
import Leangrep.GrepRegex.Literal
import Leangrep.Matcher

/-!
Port of `ripgrep/crates/regex/src/matcher.rs`: `RegexMatcherBuilder`, `RegexMatcher` and
`RegexCaptures`, with the `Matcher` and `Captures` instances.

Deliberate differences from Rust:
- The builder's setters that only assign one field of `Config` are not ported: set the field
  (`{ b with config.word := true }`). `line_terminator` (it wraps the byte) and `crlf` (it sets
  two fields) are ported.
- `try_find_iter` is not overridden: Rust's override is only faster (`Matcher.lean` header).
- The `log::trace!` call is dropped.
- `findWindow` and `findCandidateLineWindow` (not Rust's: `Matcher.lean` header) search with
  `Input.haystackStart`, so look-around sees the window's start as the haystack's.
- The cache (P17.6a, PR-12, A-22; Lean-specific, `Matcher.lean` header): Rust's `meta::Regex`
  keeps a pool of caches and each search takes one. Here `RegexCache` holds a `Meta.Cache` for
  `regex` and one for `fastLineRegex` when there is one, each from the regex's `createCache`, and
  the instance calls the `*With` searches (`searchWith`, `searchHalfWith`,
  `searchCapturesWith`) on them: the candidate-line search uses the fast-line regex's cache, the
  confirming searches the main regex's. The cache belongs to the matcher that made it.
-/
namespace Leangrep.GrepRegex

open Leangrep.Matcher (ByteSet LineTerminator Match NoError)
open Leangrep.RegexAutomata (Input PatternID)

/-- An implementation of `Matcher` on the `meta` regex. -/
structure RegexMatcher where
  /-- The configuration, with the line terminator the configured HIR supports. -/
  config : Config
  regex : RegexAutomata.Meta.Regex
  /-- A regex for inner literals that finds candidate lines (`literal.rs`), if any. -/
  fastLineRegex : Option RegexAutomata.Meta.Regex
  /-- Bytes that never appear in a match. -/
  nonMatchingBytes : ByteSet
  deriving Inhabited

/-- What `RegexMatcher`'s searches keep between calls: a `Meta.Cache` for `regex`, and one for
`fastLineRegex` when the matcher has one. Each belongs to its own regex: do not swap them. -/
structure RegexCache where
  regex : RegexAutomata.Meta.Cache
  fastLine : Option RegexAutomata.Meta.Cache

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
  let nonMatchingBytes := chir.nonMatchingBytes
  -- With a line terminator, a regex for the inner literals finds candidate lines, which the
  -- searcher confirms with `regex` (for `\w+foo\w+`, look for `foo`).
  let fastLineRegex ← (InnerLiterals.new chir regex).oneRegex
  -- The configured HIR may not support the line terminator.
  let config := { self.config with lineTerminator := chir.lineTerminator }
  return { config, regex, fastLineRegex, nonMatchingBytes }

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

/-- The search of `haystack[start..]` as a haystack of its own, with offsets in `haystack`. -/
private def window (haystack : ByteArray) (start : Nat) : Input :=
  { (Input.new haystack).setRange start with haystackStart := start }

/-- Run a search of `regex` on the cache's main half, and give the cache back with the
result. The cache is taken apart first, so the `Meta.Cache` has one owner while it runs
(P12.3's lesson: a `{ cache with .. }` would copy it). -/
@[inline] private def onRegex {α : Type} (cache : RegexCache)
    (f : RegexAutomata.Meta.Cache → α × RegexAutomata.Meta.Cache) : α × RegexCache :=
  match cache with
  | { regex, fastLine } => let (a, regex) := f regex; (a, { regex, fastLine })

/-- `findCandidateLine`'s search on `input`: with a `fastLineRegex`, its cache decides and the
line is only a candidate; without, the main regex's cache confirms. -/
private def candidateLine (m : RegexMatcher) (input : Input) (cache : RegexCache) :
    Option Matcher.LineMatchKind × RegexCache :=
  match m.fastLineRegex, cache with
  | some re, { regex, fastLine } =>
    -- `cache` comes from `newCache`, so it has one; a foreign cache gets a new one.
    let (r, fl) := (re.searchHalfWith input).run (fastLine.getD re.createCache)
    (r.map (.candidate ·.offset), { regex, fastLine := some fl })
  | none, _ =>
    onRegex cache fun c =>
      let (r, c) := (m.regex.searchHalfWith input).run c
      (r.map (.confirmed ·.offset), c)

end RegexMatcher

instance : Matcher.Captures RegexCaptures where
  len c := c.caps.groupInfo.allGroupLen
  get c i := (c.caps.getGroup i).map fun s => Match.new s.start s.end

instance : Matcher RegexMatcher RegexCaptures NoError RegexCache where
  newCache m := { regex := m.regex.createCache, fastLine := m.fastLineRegex.map (·.createCache) }
  findAt m haystack pos cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchWith (RegexMatcher.input haystack pos)).run c
    (cache, .ok (r.map fun x => Match.new x.start x.end))
  newCaptures m := .ok ⟨m.regex.createCaptures⟩
  captureCount m := m.regex.capturesLen
  captureIndex m name := m.regex.groupInfo.toIndex PatternID.ZERO name
  capturesAt m haystack pos caps cache :=
    let (c, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchCapturesWith (RegexMatcher.input haystack pos) caps.caps).run c
    (cache, .ok (⟨c⟩, c.isMatch))
  shortestMatchAt m haystack pos cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchHalfWith (RegexMatcher.input haystack pos)).run c
    (cache, .ok (r.map (·.offset)))
  nonMatchingBytes m := some m.nonMatchingBytes
  lineTerminator m := m.config.lineTerminator
  findCandidateLine m haystack cache :=
    let (r, cache) := m.candidateLine (Input.new haystack) cache
    (cache, .ok r)
  findWindow m haystack start cache :=
    let (r, cache) := RegexMatcher.onRegex cache fun c =>
      (m.regex.searchWith (RegexMatcher.window haystack start)).run c
    (cache, .ok (r.map fun x => Match.new x.start x.end))
  findCandidateLineWindow m haystack start cache :=
    let (r, cache) := m.candidateLine (RegexMatcher.window haystack start) cache
    (cache, .ok r)

end Leangrep.GrepRegex

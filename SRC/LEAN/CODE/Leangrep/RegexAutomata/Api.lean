import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexAutomata.Util.Primitives
import CODE.Leangrep.RegexAutomata.Util.Search

/-!
The contract of the regex-automata port (PLAN.md Phase 1): the two configurations of
`meta::Regex` with Rust's defaults, and `Api`, whose fields are the operations of
`meta::Regex` that grep-regex, globset and the regex test suite use. Task P3.11 defines
`RegexAutomata.api` from the real functions.

`Api` takes the types that later tasks define as parameters: the compiled `Regex` and its
`BuildError` (P3.11, `Meta/Regex.lean`, `Meta/Error.lean`), and `Captures` and `GroupInfo`
(P3.4, `Util/Captures.lean`). So P3.11 writes `api : Api Meta.Regex Captures GroupInfo
BuildError`.

Deliberate differences from Rust:
- Rust keeps every `meta::Config` knob as an `Option` so configurations can be merged
  (`overwrite`). Here each field holds its effective value, defaulting to what Rust's getter
  returns when the knob is unset.
- `Config` keeps the DFA, one-pass and cache knobs so ported call sites compile; the PikeVM
  facade ignores them (D-006). Not ported: `pre` (custom prefilters) and `which_captures`;
  ripgrep sets neither.
- Searches take no `Cache`: the facade creates its own state per search.
-/
namespace Leangrep.RegexAutomata

/-- `util::syntax::Config`: the regex-syntax options for building from pattern strings, with
regex-syntax's defaults. -/
structure SyntaxConfig where
  caseInsensitive : Bool := false
  multiLine : Bool := false
  dotMatchesNewLine : Bool := false
  crlf : Bool := false
  lineTerminator : UInt8 := '\n'.toUInt8
  swapGreed : Bool := false
  ignoreWhitespace : Bool := false
  unicode : Bool := true
  utf8 : Bool := true
  nestLimit : UInt32 := 250
  octal : Bool := false
  deriving BEq, Repr, Inhabited

/-- `meta::Config`, each field at the value Rust's getter returns by default. -/
structure Config where
  matchKind : MatchKind := .leftmostFirst
  /-- Forbid empty matches that split a UTF-8 encoded code point. -/
  utf8Empty : Bool := true
  /-- Extract prefix literals for a prefilter, or for the `Pre` strategy when they are the
  whole regex (P12.5). -/
  autoPrefilter : Bool := true
  /-- Maximum NFA size in bytes; `none` for no limit. -/
  nfaSizeLimit : Option Nat := some (10 * (1 <<< 20))
  /-- Ignored (no one-pass DFA). -/
  onepassSizeLimit : Option Nat := some (1 <<< 20)
  /-- The capacity in bytes of each lazy DFA cache (one for the forward and one for the reverse DFA,
  in every `Cache`), by Rust's accounting (`Hybrid.Cache.memoryUsage`). A value below the larger of
  the two NFAs' minimum capacities builds no lazy DFA, and `Core` goes on without it
  (`meta/wrappers.rs:588-612`); grep-regex passes `--dfa-size-limit` here. -/
  hybridCacheCapacity : Nat := 2 * (1 <<< 20)
  /-- Build a lazy DFA for `Core` (`Hybrid`, `meta/wrappers.rs`), which a search tries before the
  PikeVM. It is not built when the NFA is too big for the capacity. -/
  hybrid : Bool := true
  /-- Ignored. -/
  dfa : Bool := true
  /-- Ignored. -/
  dfaSizeLimit : Option Nat := some (40 * (1 <<< 10))
  /-- Ignored. -/
  dfaStateLimit : Option Nat := some 30
  /-- Ignored. -/
  onepass : Bool := true
  /-- Ignored (the bounded backtracker is Phase 12). -/
  backtrack : Bool := true
  /-- Use the NFA's byte classes in the lazy DFA (`byte_classes`; one class for each byte when off). -/
  byteClasses : Bool := true
  /-- The byte that `(?m:^)` and `(?m:$)` treat as a line terminator in the NFA. -/
  lineTerminator : UInt8 := '\n'.toUInt8
  deriving BEq, Repr, Inhabited

/-- The operations of `meta::Regex`, over the types later tasks define. -/
structure Api (Regex Captures GroupInfo BuildError : Type) where
  /-- `Builder::build`: one pattern string. -/
  build : SyntaxConfig → Config → String → Except BuildError Regex
  /-- `Builder::build_many`: several patterns; pattern IDs are their indices. -/
  buildMany : SyntaxConfig → Config → Array String → Except BuildError Regex
  /-- `Builder::build_from_hir` -/
  buildFromHir : Config → RegexSyntax.Hir → Except BuildError Regex
  /-- `Builder::build_many_from_hir` -/
  buildManyFromHir : Config → Array RegexSyntax.Hir → Except BuildError Regex
  /-- `Regex::is_match` (an earliest search). -/
  isMatch : Regex → Input → Bool
  /-- `Regex::find` -/
  find : Regex → Input → Option Match
  /-- `Regex::search`, the same as `find` for an `Input`. -/
  search : Regex → Input → Option Match
  /-- `Regex::search_half`: only the end of the match. -/
  searchHalf : Regex → Input → Option HalfMatch
  /-- `Regex::search_captures`: the match with its capture groups. -/
  searchCaptures : Regex → Input → Captures
  /-- `Regex::find_iter`: successive non-overlapping matches, with Rust's rules for empty
  matches. -/
  findIter : Regex → Input → Array Match
  /-- `Regex::create_captures`: empty captures sized for this regex. -/
  createCaptures : Regex → Captures
  /-- `Regex::pattern_len` -/
  patternLen : Regex → Nat
  /-- `Regex::captures_len`: the capture groups of all patterns together, each pattern's
  implicit group 0 included. -/
  capturesLen : Regex → Nat
  /-- `Regex::group_info`, which maps group names to indices (`GroupInfo::to_index`). -/
  groupInfo : Regex → GroupInfo

end Leangrep.RegexAutomata

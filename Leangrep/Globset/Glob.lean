import Leangrep.Globset.Api
import Leangrep.RegexSyntax
import Leangrep.RegexAutomata.Meta.Regex

/-!
Port of `ripgrep/crates/globset/src/glob.rs` (PLAN.md P7.1, P7.2): `Token`, `Glob`,
`GlobBuilder`, the parser, the translation of tokens to a regex string, and `GlobMatcher`.

Deliberate differences from Rust:
- `GlobBuilder`'s setters are not ported: the options are a `GlobOptions` record (`Api.lean`),
  set with Lean's structure update.
- `Tokens` is `Array Token`; the parser is a state monad over the glob's characters, and
  `parse_class` rolls back by saving the position instead of cloning the iterator.
- `is_separator` is `c == '/'` (Linux only, D-014), so the `!backslash_escape` branch of
  `parse_backslash` always pushes a literal `\`.
- Not yet ported: `MatchStrategy`, `GlobStrategic` and the literal-extraction methods
  (`literal`, `ext`, `required_ext`, `prefix`, `suffix`, `basename_tokens`,
  `basename_literal`), which only serve the match strategies (Phase 12, D-013).
  `GlobMatcher` always matches with the glob's regex.
-/
namespace Leangrep.Globset

/-- `std::path::is_separator` on Unix. -/
@[inline] def isSeparator (c : Char) : Bool := c == '/'

/-- One element of a parsed glob. -/
inductive Token where
  | literal (c : Char)
  | any
  | zeroOrMore
  | recursivePrefix
  | recursiveSuffix
  | recursiveZeroOrMore
  | «class» (negated : Bool) (ranges : Array (Char × Char))
  | alternates (alts : Array (Array Token))
  deriving BEq, Repr, Inhabited

/-- A parsed glob: the text as written, its regex, its options and its tokens. -/
structure Glob where
  glob : String
  re : String
  opts : GlobOptions
  tokens : Array Token
  deriving Repr, Inhabited

/-- Rust's `PartialEq`: the glob text and the options, not the tokens. -/
instance : BEq Glob := ⟨fun a b => a.glob == b.glob && a.opts == b.opts⟩

instance : ToString Glob := ⟨Glob.glob⟩

/-- A glob and the options to parse it with. -/
structure GlobBuilder where
  glob : String
  opts : GlobOptions := {}

/-- Convert a byte string to a regex literal: ASCII bytes are escaped as regex-syntax
escapes them, every other byte becomes `\xNN`. -/
def bytesToEscapedLiteral (bs : ByteArray) : String :=
  bs.foldl (init := "") fun s b =>
    if b ≤ 0x7F then RegexSyntax.escapeInto (Char.ofNat b.toNat).toString s
    else
      let hex := Nat.toDigits 16 b.toNat
      s ++ "\\x" ++ String.ofList (if hex.length < 2 then '0' :: hex else hex)

/-- Convert a character to a regex literal for a non-Unicode regex. -/
def charToEscapedLiteral (c : Char) : String :=
  bytesToEscapedLiteral c.toString.toUTF8

namespace Tokens

/-- `tokens_to_regex`: append the regex for `tokens` to `re`. -/
partial def tokensToRegex (options : GlobOptions) (tokens : Array Token) (re : String) :
    String :=
  tokens.foldl (init := re) fun re tok =>
    match tok with
    | .literal c => re ++ charToEscapedLiteral c
    | .any => re ++ (if options.literalSeparator then "[^/]" else ".")
    | .zeroOrMore => re ++ (if options.literalSeparator then "[^/]*" else ".*")
    | .recursivePrefix => re ++ "(?:/?|.*/)"
    | .recursiveSuffix => re ++ "/.*"
    | .recursiveZeroOrMore => re ++ "(?:/|/.*/)"
    | .class negated ranges =>
      let re := re.push '['
      let re := if negated then re.push '^' else re
      let re := ranges.foldl (init := re) fun re (s, e) =>
        if s == e then re ++ charToEscapedLiteral s
        else re ++ charToEscapedLiteral s ++ "-" ++ charToEscapedLiteral e
      re.push ']'
    | .alternates patterns =>
      let parts := patterns.filterMap fun pat =>
        let altre := tokensToRegex options pat ""
        if !altre.isEmpty || options.emptyAlternates then some altre else none
      -- An empty set of parts would give the invalid regex `()`.
      if parts.isEmpty then re else re ++ "(?:" ++ "|".intercalate parts.toList ++ ")"

/-- `to_regex_with`: a regex with the matching semantics of the glob and options. -/
def toRegexWith (tokens : Array Token) (options : GlobOptions) : String :=
  let re := "(?-u)" ++ (if options.caseInsensitive then "(?i)" else "") ++ "^"
  match tokens with
  -- The glob `**` alone matches everything.
  | #[.recursivePrefix] => re ++ ".*$"
  | _ => tokensToRegex options tokens re ++ "$"

end Tokens

/-- The parser's state. -/
structure Parser where
  glob : String
  chars : Array Char
  /-- The index in `chars` of the next character. -/
  pos : Nat := 0
  /-- Marks the index in `branches` where each open alternation started. -/
  alternatesStack : Array Nat := #[]
  /-- The alternation branches being parsed; tokens go to the last one. -/
  branches : Array (Array Token) := #[#[]]
  prev : Option Char := none
  cur : Option Char := none
  /-- An unclosed `[` was seen (only with `allowUnclosedClass`); no later `[` can close. -/
  foundUnclosedClass : Bool := false
  opts : GlobOptions

namespace Parser

abbrev M := StateT Parser (Except Error)

def error (kind : ErrorKind) : M α := do
  throw { glob := some (← get).glob, kind }

def bump : M (Option Char) :=
  modifyGet fun p =>
    let c := p.chars[p.pos]?
    (c, { p with prev := p.cur, cur := c, pos := if c.isSome then p.pos + 1 else p.pos })

def peek : M (Option Char) := return (← get).chars[(← get).pos]?

def pushToken (tok : Token) : M Unit := do
  let p ← get
  if p.branches.isEmpty then error .unopenedAlternates
  set { p with branches := p.branches.modify (p.branches.size - 1) (·.push tok) }

def popToken : M Token := do
  let p ← get
  let some pat := p.branches.back? | error .unopenedAlternates
  let some tok := pat.back?
    | panic! "popToken on an empty branch" -- unreachable: parseStar checks haveTokens first
  set { p with branches := p.branches.set! (p.branches.size - 1) pat.pop }
  return tok

def haveTokens : M Bool := do
  let some pat := (← get).branches.back? | error .unopenedAlternates
  return !pat.isEmpty

def pushAlternate : M Unit :=
  modify fun p => { p with
    alternatesStack := p.alternatesStack.push p.branches.size
    branches := p.branches.push #[] }

def popAlternate : M Unit := do
  let p ← get
  let some start := p.alternatesStack.back? | error .unopenedAlternates
  set { p with
    alternatesStack := p.alternatesStack.pop
    branches := p.branches.extract 0 start }
  pushToken (.alternates (p.branches.extract start p.branches.size))

def parseComma : M Unit := do
  -- Outside an alternation a comma is a literal; inside, it starts a new branch.
  if (← get).alternatesStack.isEmpty then pushToken (.literal ',')
  else modify fun p => { p with branches := p.branches.push #[] }

def parseBackslash : M Unit := do
  if (← get).opts.backslashEscape then
    match ← bump with
    | none => error .danglingEscape
    | some c => pushToken (.literal c)
  else
    -- `is_separator('\\')` is false on Unix.
    pushToken (.literal '\\')

/-- A `**` that is not recursive is two `*`s. -/
def pushTwoStars : M Unit := do
  pushToken .zeroOrMore
  pushToken .zeroOrMore

def parseStar : M Unit := do
  let prev := (← get).prev
  if (← peek) != some '*' then
    pushToken .zeroOrMore
    return
  let _ ← bump
  if !(← haveTokens) then
    if !((← peek).map isSeparator |>.getD true) then pushTwoStars
    else
      pushToken .recursivePrefix
      let _ ← bump
    return
  if !(prev.map isSeparator |>.getD false) then
    if (← get).branches.size ≤ 1 || (prev != some ',' && prev != some '{') then
      pushTwoStars
      return
  let multi := (← get).branches.size ≥ 2
  -- `some isSuffix`, or `none` when the `**` is two `*`s.
  let isSuffix : Option Bool := match ← peek with
    | none => some true
    | some ',' | some '}' => if multi then some true else none
    | some c => if isSeparator c then some false else none
  let some isSuffix := isSuffix
    | pushTwoStars
  -- Consume the end of input or the separator.
  if (← peek).all isSeparator then let _ ← bump
  match ← popToken with
  | .recursivePrefix => pushToken .recursivePrefix
  | .recursiveSuffix => pushToken .recursiveSuffix
  | _ => pushToken (if isSuffix then .recursiveSuffix else .recursiveZeroOrMore)

def parseClass : M Unit := do
  -- Saved for the rollback to a literal `[`.
  let saved ← get
  let addToLastRange (ranges : Array (Char × Char)) (add : Char) :
      M (Array (Char × Char)) := do
    let some (s, _) := ranges.back?
      | panic! "class range without a start" -- unreachable: inRange needs a range
    if add < s then error (.invalidRange s add)
    return ranges.set! (ranges.size - 1) (s, add)
  let negated ← match ← peek with
    | some '!' | some '^' => do let _ ← bump; pure true
    | _ => pure false
  let mut ranges : Array (Char × Char) := #[]
  let mut first := true
  let mut inRange := false
  repeat
    let some c ← bump
      | if (← get).opts.allowUnclosedClass then
          set { saved with foundUnclosedClass := true }
          pushToken (.literal '[')
          return
        else error .unclosedClass
    match c with
    | ']' =>
      if first then ranges := ranges.push (']', ']')
      else break
    | '-' =>
      if first then ranges := ranges.push ('-', '-')
      else if inRange then
        ranges ← addToLastRange ranges '-'
        inRange := false
      else inRange := true
    | c =>
      if inRange then ranges ← addToLastRange ranges c
      else ranges := ranges.push (c, c)
      inRange := false
    first := false
  -- A `-` last in the class is a literal.
  if inRange then ranges := ranges.push ('-', '-')
  pushToken (.class negated ranges)

partial def parse : M Unit := do
  let some c ← bump | return
  match c with
  | '?' => pushToken .any
  | '*' => parseStar
  | '[' => if (← get).foundUnclosedClass then pushToken (.literal '[') else parseClass
  | '{' => pushAlternate
  | '}' => popAlternate
  | ',' => parseComma
  | '\\' => parseBackslash
  | c => pushToken (.literal c)
  parse

end Parser

/-- `GlobBuilder::build`: parse the glob and translate it to a regex. -/
def GlobBuilder.build (b : GlobBuilder) : Except Error Glob := do
  let ((), p) ← Parser.parse.run { glob := b.glob, chars := b.glob.toList.toArray, opts := b.opts }
  if p.branches.size > 1 then
    throw { glob := some b.glob, kind := .unclosedAlternates }
  let tokens := p.branches[0]?.getD #[]
  return { glob := b.glob, re := Tokens.toRegexWith tokens b.opts, opts := b.opts, tokens }

/-- `Glob::new`: build with default options. -/
def Glob.new (glob : String) : Except Error Glob :=
  GlobBuilder.build { glob }

/-- `Glob::regex`. -/
def Glob.regex (g : Glob) : String := g.re

open RegexAutomata in
/-- `new_regex` of `lib.rs`: compile a glob's regex as globset does (bytes, `.` matches `\n`,
empty matches anywhere). -/
def newRegex (pat : String) : Except Error Meta.Regex :=
  let syn : SyntaxConfig := { utf8 := false, dotMatchesNewLine := true }
  let config : Config := {
    utf8Empty := false, nfaSizeLimit := some (10 * (1 <<< 20)),
    hybridCacheCapacity := 10 * (1 <<< 20) }
  (Meta.Regex.builder.«syntax» syn |>.configure config |>.build pat).mapError
    fun err => { glob := some pat, kind := .regex (toString err) }

/-- A matcher for a single glob. -/
structure GlobMatcher where
  pat : Glob
  re : RegexAutomata.Meta.Regex
  deriving Inhabited

/-- `Glob::compile_matcher`. -/
def Glob.compileMatcher (g : Glob) : GlobMatcher :=
  match newRegex g.re with
  | .ok re => { pat := g, re }
  | .error _ =>
    -- Rust: `expect("regex compilation shouldn't fail")`.
    panic! "regex compilation shouldn't fail" -- unreachable: a glob's regex always parses

/-- `GlobMatcher::is_match_candidate`. -/
def GlobMatcher.isMatchCandidate (m : GlobMatcher) (path : Candidate) : Bool :=
  m.re.isMatch (.new path.path)

/-- `GlobMatcher::glob`. -/
def GlobMatcher.glob (m : GlobMatcher) : Glob := m.pat

end Leangrep.Globset

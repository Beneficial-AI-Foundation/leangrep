import CODE.Leangrep.Globset.Api
import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexAutomata.Meta.Regex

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
- `MatchStrategy` and the literal-extraction methods (`literal`, `ext`, `required_ext`,
  `prefix`, `suffix`, `basename_tokens`, `basename_literal`) serve `GlobSet`'s strategies
  (P12.10a, D-013). `GlobStrategic` is `#[cfg(test)]` in Rust and is not ported:
  `GlobMatcher` always matches with the glob's regex.
- `Glob.basenamePrefix`, `Glob.basenameSuffix` and `Glob.componentLiteral` are not in `glob.rs`
  (DECISIONS.md A-25, PLAN.md P13.18). `MatchStrategy.new` uses them (P13.20): three strategies
  that are not Rust's, `basenamePrefix`, `basenameSuffix` and `component`, which take globs that
  Rust leaves to the regex strategy or to a required extension's regex. Reason: rg
  matches a glob set with one multi-pattern regex and an overlapping search on its lazy DFA; the
  port has no overlapping search, and a regex per glob per path is 100 times rg (A-25).
- `newRegex` builds the regex with `hybrid := false` (P17.5): Rust's globset has the lazy DFA,
  with its cache in the regex's pool; here each search of a path makes a new cache, and the
  lazy DFA determinizing from scratch for every path took `walk_ignore_rules` from 3.0 s to
  22.9 s. The PikeVM answers the same (PROGRESS.md, session 156).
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
def tokensToRegex (options : GlobOptions) (tokens : Array Token) (re : String) :
    String :=
  tokens.foldl (init := re) fun re tok =>
    match _h : tok with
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
termination_by sizeOf tokens
decreasing_by
  have h1 := Array.sizeOf_lt_of_mem ‹tok ∈ tokens›
  have h2 := Array.sizeOf_lt_of_mem ‹pat ∈ patterns›
  rw [_h] at h1
  simp at h1
  omega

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

/-- `parse`: Rust's `while let Some(c) = p.bump()` loop, as a `repeat` (it unfolds with
`Lean.Loop.forIn_eq_of_monadTail`; a recursion could not be measured, since the position is in
the state). -/
def parse : M Unit := do
  repeat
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

/-- The characters of `ts` as a string, when every token is a literal. -/
def literalString (ts : Array Token) : Option String :=
  ts.foldlM (init := "") fun lit t => match t with
    | .literal c => some (lit.push c)
    | _ => none

/-- `Glob::literal`: the glob as a literal, when it must match an entire path exactly. -/
def Glob.literal (g : Glob) : Option String := do
  guard !g.opts.caseInsensitive
  let lit ← literalString g.tokens
  if lit.isEmpty then none else some lit

/-- `Glob::ext`: an extension (with the `.`), when the glob matches a path if and only if the
path has that extension. The guards use `matches`, not `==`: `Token`'s derived `==` is opaque, so
no proof could read the token off a guard (DECISIONS.md PR-16, A-26, A-28). Same meaning. -/
def Glob.ext (g : Glob) : Option String := do
  guard !g.opts.caseInsensitive
  let ts := g.tokens
  let _ ← ts[0]?
  let start := if (ts[0]? matches some Token.recursivePrefix) then 1 else 0
  -- Without a recursive prefix, `*` only counts if it can match a `/`.
  guard ((ts[start]? matches some Token.zeroOrMore) && !(start == 0 && g.opts.literalSeparator))
  guard (ts[start + 1]? matches some (Token.literal '.'))
  (ts.extract (start + 2) ts.size).foldlM (init := ".") fun lit t => match t with
    | .literal '.' | .literal '/' => none
    | .literal c => some (lit.push c)
    | _ => none

/-- `Glob::required_ext`: an extension a path must have to match; not sufficient. -/
def Glob.requiredExt (g : Glob) : Option String := Id.run do
  if g.opts.caseInsensitive then return none
  let mut ext : Array Char := #[] -- built in reverse
  for t in g.tokens.reverse do
    match t with
    | .literal '/' => return none
    | .literal c =>
      ext := ext.push c
      if c == '.' then break
    | _ => return none
  if ext.back? != some '.' then return none
  return some (String.ofList ext.reverse.toList)

/-- `Glob::prefix`: a literal prefix, when a path matching it matches the glob. -/
def Glob.prefix (g : Glob) : Option String := do
  guard !g.opts.caseInsensitive
  let ts := g.tokens
  let last ← ts.back?
  let (end_, needSep) ← match last with
    -- A trailing `*` that cannot match `/` does not make a prefix match a whole match.
    | .zeroOrMore => if g.opts.literalSeparator then none else some (ts.size - 1, false)
    | .recursiveSuffix => some (ts.size - 1, true)
    | _ => some (ts.size, false)
  let lit ← literalString (ts.extract 0 end_)
  let lit := if needSep then lit.push '/' else lit
  if lit.isEmpty then none else some lit

/-- `Glob::suffix`: a literal suffix, when a path with it matches the glob; with `true` when the
suffix (which then starts with `/`) must also match the whole path without that `/`. The guards use
`matches`, not `==`: `Token`'s derived `==` is opaque (DECISIONS.md PR-16, A-26, A-28). Same meaning. -/
def Glob.suffix (g : Glob) : Option (String × Bool) := do
  guard !g.opts.caseInsensitive
  let ts := g.tokens
  let first ← ts[0]?
  let (start, entire, lit) :=
    if (first matches Token.recursivePrefix) then
      match ts[1]? with
      | some (.literal _) => (1, true, "/")
      | _ => (1, false, "")
    else (0, false, "")
  let t ← ts[start]?
  let start ← if (t matches Token.zeroOrMore) then
      -- With `literal_separator` a `*` cannot match everything: a suffix would be a false positive.
      if g.opts.literalSeparator then none else some (start + 1)
    else some start
  let rest ← literalString (ts.extract start ts.size)
  let lit := lit ++ rest
  if lit.isEmpty || lit == "/" then none else some (lit, entire)

/-- `Glob::basename_tokens`: the tokens that match only a path's basename. -/
def Glob.basenameTokens (g : Glob) : Option (Array Token) := do
  guard !g.opts.caseInsensitive
  -- With nothing to gobble the parent portion, matching only the basename is not correct.
  -- `matches`, not `==`: `Token`'s derived `==` is opaque (nested inductive), so no proof could
  -- read the token off the guard (DECISIONS.md PR-16, A-26). Same meaning.
  guard (g.tokens[0]? matches some Token.recursivePrefix)
  let rest := g.tokens.extract 1 g.tokens.size
  guard !rest.isEmpty
  for t in rest do
    match t with
    | .literal '/' => none
    | .literal _ => pure ()
    -- `*` and `?` that can match a `/` could reach outside the basename.
    | .any | .zeroOrMore => guard g.opts.literalSeparator
    | _ => none
  return rest

/-- `Glob::basename_literal`: `**/{literal}` with no separator in the literal. -/
def Glob.basenameLiteral (g : Glob) : Option String := do
  literalString (← g.basenameTokens)

/-- Not Rust's (PLAN.md P13.18, DECISIONS.md A-25): `**/lit*` whose `*` cannot cross a `/`. The
glob matches a path exactly when the text after the path's last `/` starts with `lit`. -/
def Glob.basenamePrefix (g : Glob) : Option String := do
  let rest ← g.basenameTokens
  guard (rest.back? matches some Token.zeroOrMore) -- `matches`, not `==`: PR-16, A-26
  let lit ← literalString rest.pop
  if lit.isEmpty then none else some lit

/-- Not Rust's: `**/*lit` whose `*` cannot cross a `/`. The glob matches a path exactly when the
text after the path's last `/` ends with `lit`. -/
def Glob.basenameSuffix (g : Glob) : Option String := do
  let rest ← g.basenameTokens
  guard (rest[0]? matches some Token.zeroOrMore) -- `matches`, not `==`: PR-16, A-26
  let lit ← literalString (rest.extract 1 rest.size)
  if lit.isEmpty then none else some lit

/-- Not Rust's: `**/lit…`, the run of literals after the `**/`. A path that matches has `lit` at
the start of one of its components; this is necessary, not sufficient. -/
def Glob.componentLiteral (g : Glob) : Option String := do
  guard !g.opts.caseInsensitive
  guard (g.tokens[0]? matches some Token.recursivePrefix) -- `matches`, not `==`: PR-16, A-26
  let run := (g.tokens.extract 1 g.tokens.size).takeWhile fun t =>
    match t with
    | .literal _ => true
    | _ => false
  let lit ← literalString run
  if lit.isEmpty then none else some lit

/-- `MatchStrategy`: how a glob can be matched without its regex. -/
inductive MatchStrategy where
  | literal (lit : String)
  | basenameLiteral (lit : String)
  | extension (ext : String)
  | prefix (pre : String)
  /-- `component`: the suffix starts with `/` and must also match a whole path without it. -/
  | suffix (suffix : String) (component : Bool)
  | requiredExtension (ext : String)
  /-- Not Rust's: the text after the last `/` starts with `lit`. -/
  | basenamePrefix (lit : String)
  /-- Not Rust's: the text after the last `/` ends with `lit`. -/
  | basenameSuffix (lit : String)
  /-- Not Rust's: `lit` must start a path component; the glob's regex confirms. -/
  | component (lit : String)
  | regex
  deriving BEq, Repr

/-- `MatchStrategy::new`. -/
def MatchStrategy.new (g : Glob) : MatchStrategy :=
  if let some lit := g.basenameLiteral then .basenameLiteral lit
  else if let some lit := g.literal then .literal lit
  else if let some ext := g.ext then .extension ext
  else if let some pre := g.prefix then .prefix pre
  else if let some sc := g.suffix then .suffix sc.1 sc.2
  -- The three below are not Rust's. They take globs that Rust leaves to a regex.
  else if let some lit := g.basenamePrefix then .basenamePrefix lit
  else if let some lit := g.basenameSuffix then .basenameSuffix lit
  else if let some ext := g.requiredExt then .requiredExtension ext
  else if let some lit := g.componentLiteral then .component lit
  else .regex

open RegexAutomata in
/-- `new_regex` of `lib.rs`: compile a glob's regex as globset does (bytes, `.` matches `\n`,
empty matches anywhere). -/
def newRegex (pat : String) : Except Error Meta.Regex :=
  let syn : SyntaxConfig := { utf8 := false, dotMatchesNewLine := true }
  let config : Config := {
    utf8Empty := false, nfaSizeLimit := some (10 * (1 <<< 20)),
    hybridCacheCapacity := 10 * (1 <<< 20),
    -- Not Rust's (its globset keeps the lazy DFA's cache in the regex's pool): a search of one
    -- path runs on a new cache, and building the lazy DFA's states anew for each path costs
    -- more than the PikeVM's whole search (P17.5, profile in PROGRESS.md).
    -- ponytail: a lazy DFA per path is slower than the PikeVM; keep a cache per glob (an
    -- `Api` proposal) and turn it back on.
    hybrid := false }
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

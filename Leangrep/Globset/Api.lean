/-!
The contract of the globset port (PLAN.md Phase 1): the glob options with Rust's defaults, the
error types of `ripgrep/crates/globset/src/lib.rs`, `Candidate`, and `Api`, whose fields are the
functions the ignore crate calls. Task P7.2 defines `Globset.api`.

`GlobOptions` is the crate-private struct of `glob.rs`, set through `GlobBuilder`'s setters;
`backslashEscape` defaults to true because `\` is not a path separator on Unix (D-014).

`Candidate` holds the path, its file name and its extension as bytes. Building one needs
`pathutil.rs`, which P7.2 ports, so its constructors are `Api` fields.

`Api` takes the types later tasks define as parameters (D-021): `Glob` (P7.1, `Glob.lean`; it
holds the parsed tokens), `GlobMatcher` and `GlobSet` (P7.2, which compile to regexes).

Deliberate differences from Rust:
- Paths are `String` (D-008), except `Candidate.fromBytes`.
- `GlobSetBuilder` is an array of globs: `buildSet` is `GlobSet::new` over it.
- Not ported: `matches_into` (returns a fresh array instead), the `Debug` forms.
-/
namespace Leangrep.Globset

/-- The options of `GlobBuilder`, with Rust's defaults. -/
structure GlobOptions where
  caseInsensitive : Bool := false
  /-- Wildcards do not match `/`: `*` matches within one path component. -/
  literalSeparator : Bool := false
  /-- `\` escapes the next character. Rust's default is `!is_separator('\\')`. -/
  backslashEscape : Bool := true
  /-- `{,a}` matches both the empty string and `a`. -/
  emptyAlternates : Bool := false
  /-- An unclosed `[` is a literal `[` instead of an error. -/
  allowUnclosedClass : Bool := false
  deriving BEq, Repr, Inhabited

/-- The kind of error that parsing a glob can give. -/
inductive ErrorKind where
  /-- Deprecated: no longer produced. -/
  | invalidRecursive
  | unclosedClass
  /-- A class range whose start is greater than its end. -/
  | invalidRange (start «end» : Char)
  | unopenedAlternates
  | unclosedAlternates
  /-- Deprecated: no longer produced. -/
  | nestedAlternates
  /-- An unescaped `\` at the end of a glob. -/
  | danglingEscape
  /-- The regex the glob translates to failed to compile. -/
  | regex (err : String)
  deriving BEq, Repr, Inhabited

namespace ErrorKind

/-- `std::error::Error::description`. -/
def description : ErrorKind → String
  | .invalidRecursive => "invalid use of **; must be one path component"
  | .unclosedClass => "unclosed character class; missing ']'"
  | .invalidRange _ _ => "invalid character range"
  | .unopenedAlternates => "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
  | .unclosedAlternates => "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
  | .nestedAlternates => "nested alternate groups are not allowed"
  | .danglingEscape => "dangling '\\'"
  | .regex err => err

/-- `Display`. -/
protected def toString : ErrorKind → String
  | .invalidRange s e => s!"invalid range; '{s}' > '{e}'"
  | k => k.description

instance : ToString ErrorKind := ⟨ErrorKind.toString⟩

end ErrorKind

/-- An error from parsing a glob. -/
structure Error where
  /-- The glob as the caller wrote it, when known. -/
  glob : Option String
  kind : ErrorKind
  deriving BEq, Repr, Inhabited

/-- `Display`. -/
protected def Error.toString (e : Error) : String :=
  match e.glob with
  | none => toString e.kind
  | some g => s!"error parsing glob '{g}': {e.kind}"

instance : ToString Error := ⟨Error.toString⟩

/-- A path prepared for matching: the whole path, its file name and the file name's extension
(from the last `.`, which is included), each empty when absent. -/
structure Candidate where
  path : ByteArray
  basename : ByteArray
  ext : ByteArray
  deriving Inhabited

/-- The functions of globset that the ignore crate and the tests call. -/
structure Api (Glob GlobMatcher GlobSet : Type) where
  /-- `GlobBuilder::new(glob)` with these options, then `build`. -/
  build : GlobOptions → String → Except Error Glob
  /-- `Glob::glob`: the glob as written. -/
  glob : Glob → String
  /-- `Glob::regex`: the regex the glob translates to. -/
  regex : Glob → String
  /-- `Glob::compile_matcher`. -/
  compileMatcher : Glob → GlobMatcher
  /-- `GlobMatcher::is_match`. -/
  isMatch : GlobMatcher → String → Bool
  /-- `GlobMatcher::is_match_candidate`. -/
  isMatchCandidate : GlobMatcher → Candidate → Bool
  /-- `GlobSet::new`, which `GlobSetBuilder::build` calls; `#[]` gives the empty set. -/
  buildSet : Array Glob → Except Error GlobSet
  /-- `GlobSet::len`. -/
  setLen : GlobSet → Nat
  /-- `GlobSet::is_match`. -/
  setIsMatch : GlobSet → String → Bool
  /-- `GlobSet::is_match_candidate`. -/
  setIsMatchCandidate : GlobSet → Candidate → Bool
  /-- `GlobSet::matches_all`. -/
  setMatchesAll : GlobSet → String → Bool
  /-- `GlobSet::matches`: the indices of the matching globs, ascending. -/
  setMatches : GlobSet → String → Array Nat
  /-- `GlobSet::matches_candidate`. -/
  setMatchesCandidate : GlobSet → Candidate → Array Nat
  /-- `Candidate::new`. -/
  candidate : String → Candidate
  /-- `Candidate::from_bytes`. -/
  candidateFromBytes : ByteArray → Candidate
  /-- `escape`: a glob that matches the string literally. -/
  escape : String → String

end Leangrep.Globset

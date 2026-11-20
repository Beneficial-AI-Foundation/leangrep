import Leangrep.Globset.Glob
import Leangrep.Globset.Pathutil
import Leangrep.Os

/-!
The crate root of the globset port, `ripgrep/crates/globset/src/lib.rs` (PLAN.md P7.2):
`GlobSet`, `GlobSetBuilder`, `Candidate`'s constructors, `escape`, and `api`, the crate's
contract (`Globset/Api.lean`).

Deliberate differences from Rust:
- Only the regex strategy (D-013): a set keeps one regex per glob and tries each in turn, so
  `matches` is the indices in order without sorting. `MatchStrategy`, the literal, basename,
  extension, prefix, suffix and required-extension strategies and `new_regex_set` are Phase 12.
- `GlobSetBuilder` is an array of globs (`Api.lean`).
- `Candidate.new` takes the bytes of an OS string path with `Os.encode` (P11.15c; D-008, A-18).
- `Error`, `ErrorKind` and `Candidate` are in `Api.lean`; `new_regex` is in `Glob.lean`.
- Not ported: `matches_into` and `matches_candidate_into` (the `matches` forms return a fresh
  array), the `Debug` forms, `Candidate::path_prefix` and `path_suffix` (strategies only).
-/
namespace Leangrep.Globset
open RegexAutomata

namespace Candidate

/-- `Candidate::from_cow`. -/
def fromCow (path : ByteArray) : Candidate :=
  let path := Pathutil.normalizePath path
  let basename := (Pathutil.fileName path).getD .empty
  let ext := (Pathutil.fileNameExt basename).getD .empty
  { path, basename, ext }

/-- `Candidate::new`. Paths are OS strings (D-008, A-18), so `from_path_lossy` is `Os.encode`: the
bytes of the path, as Rust matches them (`toUTF8` for a path with no escape character). -/
def new (path : String) : Candidate := fromCow (Os.encode path)

/-- `Candidate::from_bytes`. -/
def fromBytes (path : ByteArray) : Candidate := fromCow path

end Candidate

/-- `GlobMatcher::is_match`. -/
def GlobMatcher.isMatch (m : GlobMatcher) (path : String) : Bool :=
  m.isMatchCandidate (.new path)

/-- A set of globs matched together. -/
structure GlobSet where
  len : Nat
  -- ponytail: one regex per glob, linear in the number of globs; strategies in Phase 12
  regexes : Array Meta.Regex
  deriving Inhabited

/-- Builds a `GlobSet`: the globs added so far. -/
abbrev GlobSetBuilder := Array Glob

namespace GlobSet

/-- `GlobSet::empty`, also `Default`. -/
def empty : GlobSet := { len := 0, regexes := #[] }

def isEmpty (self : GlobSet) : Bool := self.len == 0

/-- `GlobSet::new`. A regex that fails to build is an error with no glob, as Rust's
`new_regex_set` gives. -/
def new (globs : Array Glob) : Except Error GlobSet := do
  let regexes ← globs.mapM fun g =>
    (newRegex g.regex).mapError fun e => { e with glob := none }
  return { len := globs.size, regexes }

/-- `GlobSet::is_match_candidate`. -/
def isMatchCandidate (self : GlobSet) (path : Candidate) : Bool :=
  self.regexes.any (·.isMatch (.new path.path))

/-- `GlobSet::is_match`. -/
def isMatch (self : GlobSet) (path : String) : Bool := self.isMatchCandidate (.new path)

/-- `GlobSet::matches_all_candidate`: true for the empty set. -/
def matchesAllCandidate (self : GlobSet) (path : Candidate) : Bool :=
  self.regexes.all (·.isMatch (.new path.path))

/-- `GlobSet::matches_all`. -/
def matchesAll (self : GlobSet) (path : String) : Bool := self.matchesAllCandidate (.new path)

/-- `GlobSet::matches_candidate`: the indices of the matching globs, ascending. -/
def matchesCandidate (self : GlobSet) (path : Candidate) : Array Nat := Id.run do
  let mut out := #[]
  for h : i in [0:self.regexes.size] do
    if self.regexes[i].isMatch (.new path.path) then out := out.push i
  return out

/-- `GlobSet::matches`. -/
def «matches» (self : GlobSet) (path : String) : Array Nat := self.matchesCandidate (.new path)

end GlobSet

/-- `GlobSetBuilder::build`. -/
def GlobSetBuilder.build (b : GlobSetBuilder) : Except Error GlobSet := GlobSet.new b

/-- `escape`: a glob that matches `s` literally. `!` needs no escape outside brackets. -/
def escape (s : String) : String :=
  s.foldl (init := "") fun out c =>
    match c with
    | '?' | '*' | '[' | ']' | '{' | '}' => out.push '[' |>.push c |>.push ']'
    | c => out.push c

/-- The globset contract. -/
def api : Api Glob GlobMatcher GlobSet where
  build opts glob := GlobBuilder.build { glob, opts }
  glob := Glob.glob
  regex := Glob.regex
  compileMatcher := Glob.compileMatcher
  isMatch := GlobMatcher.isMatch
  isMatchCandidate := GlobMatcher.isMatchCandidate
  buildSet := GlobSet.new
  setLen := GlobSet.len
  setIsMatch := GlobSet.isMatch
  setIsMatchCandidate := GlobSet.isMatchCandidate
  setMatchesAll := GlobSet.matchesAll
  setMatches := GlobSet.«matches»
  setMatchesCandidate := GlobSet.matchesCandidate
  candidate := Candidate.new
  candidateFromBytes := Candidate.fromBytes
  escape := escape

end Leangrep.Globset

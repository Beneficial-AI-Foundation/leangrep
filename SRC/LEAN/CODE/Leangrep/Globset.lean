import CODE.Leangrep.AhoCorasick.Packed.RabinKarp
import CODE.Leangrep.Globset.Glob
import CODE.Leangrep.Globset.Pathutil
import CODE.Leangrep.Os
import Std.Data.HashMap

/-!
The crate root of the globset port, `ripgrep/crates/globset/src/lib.rs` (PLAN.md P7.2):
`GlobSet`, `GlobSetBuilder`, `Candidate`'s constructors, `escape`, and `api`, the crate's
contract (`Globset/Api.lean`).

Deliberate differences from Rust:
- The strategies of `GlobSetBuilder::build` (P12.10a, D-013): literal, basename literal,
  extension, prefix, suffix, required extension and regex, in `Strategy`. Differences: the
  prefix and suffix strategies use the packed Rabin-Karp (P12.10b, `prefixIds`/`suffixIds`) where
  Rust runs Aho-Corasick; the regex strategy keeps one regex per glob where Rust
  builds one multi-pattern regex and asks `which_overlapping_matches` (the port's PikeVM has no
  overlapping search). The set of matching indices is the same.
- Three strategies that are not Rust's (P13.20, DECISIONS.md A-25): `basenamePrefix` (`w*`),
  `basenameSuffix` (`*w`) and `component` (`**/w/...`, a literal at the start of a path
  component, confirmed by the glob's regex). They take globs that Rust leaves to the regex
  strategy or to a required extension's regex; the answers are the same. Reason: rg matches a
  glob set with one multi-pattern regex and an overlapping search on its lazy DFA; the port has
  no overlapping search, and a regex per glob per path is 100 times rg (A-25).
- `matchesCandidate` sorts the indices with `Array.mergeSort`, where Rust uses `sort`; it has lemmas, so the proofs can use it (P13.55, A-28).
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

/-- One match strategy of a `GlobSet` (`GlobSetMatchStrategy`); each holds the glob indices it
answers for. The maps stand in for Rust's `fnv::HashMap`. -/
inductive Strategy where
  | literal (m : Std.HashMap ByteArray (Array Nat))
  | basenameLiteral (m : Std.HashMap ByteArray (Array Nat))
  | extension (m : Std.HashMap ByteArray (Array Nat))
  /-- `lits` in order, with the glob index of each; `rk` indexes them (`RabinKarp.new`). -/
  | prefix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
  /-- As `prefix`, with `rk` from `RabinKarp.newSuffix`. -/
  | suffix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
  | requiredExtension (m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)))
  /-- Not Rust's (PLAN.md P13.20): as `prefix`, asked about the text after the path's last `/`. -/
  | basenamePrefix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
  /-- Not Rust's: as `suffix`, asked about the text after the path's last `/`. -/
  | basenameSuffix (lits : Array (ByteArray × Nat)) (rk : AhoCorasick.Packed.RabinKarp)
  /-- Not Rust's: each literal with its glob's index and regex; `rk` indexes the literals. A glob
  is tried only on a path that has its literal at the start of a component. -/
  | component (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : AhoCorasick.Packed.RabinKarp)
  -- ponytail: one regex per glob, linear in their number; one multi-pattern regex with
  -- `which_overlapping_matches` needs an overlapping PikeVM search (not planned)
  | regex (regexes : Array (Nat × Meta.Regex))
  deriving Inhabited

/-- A set of globs matched together. -/
structure GlobSet where
  len : Nat
  strats : Array Strategy
  deriving Inhabited

/-- Builds a `GlobSet`: the globs added so far. -/
abbrev GlobSetBuilder := Array Glob

namespace Strategy

/-- `starts_with` of glob.rs. -/
def startsWith (needle hay : ByteArray) : Bool :=
  needle.size ≤ hay.size && (List.range needle.size).all fun i => needle[i]! == hay[i]!

/-- `ends_with` of glob.rs. -/
def endsWith (needle hay : ByteArray) : Bool :=
  needle.size ≤ hay.size &&
    (List.range needle.size).all fun i => needle[i]! == hay[hay.size - needle.size + i]!

def isMatchRe (re : Meta.Regex) (c : Candidate) : Bool := re.isMatch (.new c.path)

/-- The globs of a `component` strategy that match: at each component start of the path, the
literals that begin there, each confirmed by its glob's regex.
-- ponytail: a glob whose literal starts two components is searched twice and its index pushed
-- twice (`matchesCandidate` removes the repeat); collect the IDs first if a profile shows it. -/
def componentInto (lits : Array (ByteArray × Nat × Meta.Regex)) (rk : AhoCorasick.Packed.RabinKarp)
    (c : Candidate) (out : Array Nat) : Array Nat :=
  let p := c.path
  let at_ (s : Nat) (out : Array Nat) : Array Nat :=
    (rk.prefixIds (p.extract s p.size)).foldl (init := out) fun out id =>
      if isMatchRe lits[id]!.2.2 c then out.push lits[id]!.2.1 else out
  (List.range p.size).foldl (init := at_ 0 out) fun out j =>
    if p[j]! == '/'.toUInt8 then at_ (j + 1) out else out

/-- `GlobSetMatchStrategy::is_match`. -/
def isMatch (s : Strategy) (c : Candidate) : Bool :=
  match s with
  | .literal m => m.contains c.path
  | .basenameLiteral m => !c.basename.isEmpty && m.contains c.basename
  | .extension m => !c.ext.isEmpty && m.contains c.ext
  | .prefix _ rk => !(rk.prefixIds c.path).isEmpty
  | .suffix _ rk => !(rk.suffixIds c.path).isEmpty
  | .requiredExtension m =>
    !c.ext.isEmpty && (m.getD c.ext #[]).any fun (_, re) => isMatchRe re c
  | .basenamePrefix _ rk => !(rk.prefixIds (Pathutil.lastComponent c.path)).isEmpty
  | .basenameSuffix _ rk => !(rk.suffixIds (Pathutil.lastComponent c.path)).isEmpty
  | .component lits rk => !(componentInto lits rk c #[]).isEmpty
  | .regex rs => rs.any fun (_, re) => isMatchRe re c

/-- `GlobSetMatchStrategy::matches_all`. -/
def matchesAll (s : Strategy) (c : Candidate) : Bool :=
  match s with
  | .literal m | .basenameLiteral m | .extension m => m.size == 1 && s.isMatch c
  -- the IDs are distinct, so all of them match when their number is the needles'
  | .prefix lits rk => (rk.prefixIds c.path).size == lits.size
  | .suffix lits rk => (rk.suffixIds c.path).size == lits.size
  | .requiredExtension m =>
    !c.ext.isEmpty && match m.get? c.ext with
      | none => false
      | some rs => rs.all fun (_, re) => isMatchRe re c
  | .basenamePrefix lits rk => (rk.prefixIds (Pathutil.lastComponent c.path)).size == lits.size
  | .basenameSuffix lits rk => (rk.suffixIds (Pathutil.lastComponent c.path)).size == lits.size
  | .component lits _ => lits.all fun (_, _, re) => isMatchRe re c
  | .regex rs => rs.all fun (_, re) => isMatchRe re c

/-- `GlobSetMatchStrategy::matches_into`: the indices of the globs this strategy matches. -/
def matchesInto (s : Strategy) (c : Candidate) (out : Array Nat) : Array Nat :=
  match s with
  | .literal m => out ++ m.getD c.path #[]
  | .basenameLiteral m => if c.basename.isEmpty then out else out ++ m.getD c.basename #[]
  | .extension m => if c.ext.isEmpty then out else out ++ m.getD c.ext #[]
  | .prefix lits rk => (rk.prefixIds c.path).foldl (init := out) fun out id => out.push lits[id]!.2
  | .suffix lits rk => (rk.suffixIds c.path).foldl (init := out) fun out id => out.push lits[id]!.2
  | .requiredExtension m =>
    if c.ext.isEmpty then out
    else (m.getD c.ext #[]).foldl (init := out) fun out (i, re) =>
      if isMatchRe re c then out.push i else out
  | .basenamePrefix lits rk =>
    (rk.prefixIds (Pathutil.lastComponent c.path)).foldl (init := out) fun out id => out.push lits[id]!.2
  | .basenameSuffix lits rk =>
    (rk.suffixIds (Pathutil.lastComponent c.path)).foldl (init := out) fun out id => out.push lits[id]!.2
  | .component lits rk => componentInto lits rk c out
  | .regex rs => rs.foldl (init := out) fun out (i, re) =>
    if isMatchRe re c then out.push i else out

end Strategy

namespace GlobSet

/-- `GlobSet::empty`, also `Default`. -/
def empty : GlobSet := { len := 0, strats := #[] }

def isEmpty (self : GlobSet) : Bool := self.len == 0

def addTo (m : Std.HashMap ByteArray (Array Nat)) (key : String) (i : Nat) :
    Std.HashMap ByteArray (Array Nat) :=
  m.alter key.toUTF8 fun v => some ((v.getD #[]).push i)

/-- `GlobSet::new`. A regex that fails to build is an error with no glob, as Rust's
`new_regex_set` gives; a required extension's regex keeps its glob (`new_regex`). -/
def new (globs : Array Glob) : Except Error GlobSet := do
  if globs.isEmpty then return empty
  let mut lits : Std.HashMap ByteArray (Array Nat) := {}
  let mut baseLits : Std.HashMap ByteArray (Array Nat) := {}
  let mut exts : Std.HashMap ByteArray (Array Nat) := {}
  let mut prefixes : Array (ByteArray × Nat) := #[]
  let mut suffixes : Array (ByteArray × Nat) := #[]
  let mut requiredExts : Std.HashMap ByteArray (Array (Nat × String)) := {}
  let mut basePrefixes : Array (ByteArray × Nat) := #[]
  let mut baseSuffixes : Array (ByteArray × Nat) := #[]
  let mut components : Array (ByteArray × Nat × String) := #[]
  let mut regexes : Array (Nat × String) := #[]
  for h : i in [0:globs.size] do
    let g := globs[i]
    match MatchStrategy.new g with
    | .literal lit => lits := addTo lits lit i
    | .basenameLiteral lit => baseLits := addTo baseLits lit i
    | .extension ext => exts := addTo exts ext i
    | .prefix pre => prefixes := prefixes.push (pre.toUTF8, i)
    | .suffix suffix component =>
      -- `**/foo/bar` also matches the path `foo/bar`, which has no `/` before it.
      if component then lits := addTo lits (suffix.drop 1).toString i
      suffixes := suffixes.push (suffix.toUTF8, i)
    | .requiredExtension ext =>
      requiredExts := requiredExts.alter ext.toUTF8 fun v => some ((v.getD #[]).push (i, g.regex))
    | .basenamePrefix lit => basePrefixes := basePrefixes.push (lit.toUTF8, i)
    | .basenameSuffix lit => baseSuffixes := baseSuffixes.push (lit.toUTF8, i)
    | .component lit => components := components.push (lit.toUTF8, i, g.regex)
    | .regex => regexes := regexes.push (i, g.regex)
  let mut strats : Array Strategy := #[]
  -- Only the populated strategies, in Rust's order.
  if !exts.isEmpty then strats := strats.push (.extension exts)
  if !baseLits.isEmpty then strats := strats.push (.basenameLiteral baseLits)
  if !lits.isEmpty then strats := strats.push (.literal lits)
  if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (suffixes.map (·.1)) then
    strats := strats.push (.suffix suffixes rk)
  if let some rk := AhoCorasick.Packed.RabinKarp.new (prefixes.map (·.1)) then
    strats := strats.push (.prefix prefixes rk)
  if let some rk := AhoCorasick.Packed.RabinKarp.newSuffix (baseSuffixes.map (·.1)) then
    strats := strats.push (.basenameSuffix baseSuffixes rk)
  if let some rk := AhoCorasick.Packed.RabinKarp.new (basePrefixes.map (·.1)) then
    strats := strats.push (.basenamePrefix basePrefixes rk)
  if !requiredExts.isEmpty then
    let mut m : Std.HashMap ByteArray (Array (Nat × Meta.Regex)) := {}
    for (ext, rs) in requiredExts.toList do
      let mut compiled := #[]
      for (i, re) in rs do compiled := compiled.push (i, ← newRegex re)
      m := m.insert ext compiled
    strats := strats.push (.requiredExtension m)
  if let some rk := AhoCorasick.Packed.RabinKarp.new (components.map (·.1)) then
    let compiled ← components.mapM fun (lit, i, re) =>
      (newRegex re).mapError (fun e => { e with glob := none }) |>.map (lit, i, ·)
    strats := strats.push (.component compiled rk)
  if !regexes.isEmpty then
    let rs ← regexes.mapM fun (i, re) =>
      (newRegex re).mapError (fun e => { e with glob := none }) |>.map (i, ·)
    strats := strats.push (.regex rs)
  return { len := globs.size, strats }

/-- `GlobSet::is_match_candidate`. -/
def isMatchCandidate (self : GlobSet) (path : Candidate) : Bool :=
  !self.isEmpty && self.strats.any (·.isMatch path)

/-- `GlobSet::is_match`. -/
def isMatch (self : GlobSet) (path : String) : Bool := self.isMatchCandidate (.new path)

/-- `GlobSet::matches_all_candidate`: true for the empty set. -/
def matchesAllCandidate (self : GlobSet) (path : Candidate) : Bool :=
  self.strats.all (·.matchesAll path)

/-- `GlobSet::matches_all`. -/
def matchesAll (self : GlobSet) (path : String) : Bool := self.matchesAllCandidate (.new path)

/-- `GlobSet::matches_candidate_into`, with a fresh array: the indices of the matching globs,
sorted and without duplicates. -/
def matchesCandidate (self : GlobSet) (path : Candidate) : Array Nat :=
  if self.isEmpty then #[] else
  let all := (self.strats.foldl (init := #[]) fun out s => s.matchesInto path out).mergeSort (· ≤ ·)
  all.foldl (init := #[]) fun out i => if out.back? == some i then out else out.push i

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

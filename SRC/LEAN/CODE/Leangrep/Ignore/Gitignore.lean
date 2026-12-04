import CODE.Leangrep.Ignore.Api
import CODE.Leangrep.Ignore.Pathutil
import CODE.Leangrep.Globset
import CODE.Leangrep.Bstr.ByteSlice
import CODE.Leangrep.Os
import CODE.Leangrep.RegexAutomata.Meta.Regex

/-!
Port of `ripgrep/crates/ignore/src/gitignore.rs` (PLAN.md P8.1): `Gitignore` and
`GitignoreBuilder`. `Gitignore.Glob` is in `Ignore/Api.lean` (P1.7).

Deliberate differences from Rust:
- `GitignoreBuilder.add` takes the file's contents; its caller reads the file (D-005). Lines
  are split as `BufRead::lines` splits them; a line that is not UTF-8 ends the file with an
  I/O error, as in Rust.
- `Gitignore::new`, `Gitignore::global`, `build_global` and the git configuration readers
  (`gitconfig_excludes_path`, ...) read files and the environment: they are in the I/O half
  of the crate (P8.4). `parse_excludes_file` and `expand_tilde` stay here and take the home
  directory as an argument instead of reading `$HOME`. The home directory is an OS string
  (D-008, A-18) and `expand_tilde` takes its `to_string_lossy` (U+FFFD for bytes that are not
  UTF-8); the path `parse_excludes_file` returns is text, so it is made an OS string again.
- `case_insensitive` returns the builder, not a `Result` (Rust's own TODO says it should).
- The pool of match vectors is not ported: `GlobSet.matchesCandidate` returns a fresh array.
- `matched_path_or_any_parents` panics, as Rust's `assert!` does, on a path that is not under
  the root; `stripUnderRoot` is the check as a value, so the test of that panic is portable.
- `add_str` (test-only in Rust) is `addStr`, kept public for the tests.
-/
namespace Leangrep.Ignore

/-- `Gitignore`: the globs of one or more gitignore files in one directory. -/
structure Gitignore where
  set : Globset.GlobSet
  root : String
  globs : Array Gitignore.Glob
  numIgnores : Nat
  numWhitelists : Nat
  deriving Inhabited

/-- `GitignoreBuilder`. -/
structure GitignoreBuilder where
  builder : Globset.GlobSetBuilder
  root : String
  globs : Array Gitignore.Glob
  isCaseInsensitive : Bool
  allowsUnclosedClass : Bool

namespace Gitignore

/-- `Gitignore::empty`: matches nothing; its path is empty. -/
def empty : Gitignore :=
  { set := .empty, root := "", globs := #[], numIgnores := 0, numWhitelists := 0 }

/-- `path`: the directory all matches are relative to. -/
def path (self : Gitignore) : String := self.root

def isEmpty (self : Gitignore) : Bool := self.set.isEmpty

/-- `len`: the number of globs. -/
def len (self : Gitignore) : Nat := self.set.len

/-- `matched_stripped`: the last glob (highest precedence) that matches, skipping
directory-only globs when the path is not a directory. -/
def matchedStripped (self : Gitignore) (path : String) (isDir : Bool) : Match Gitignore.Glob :=
  if self.isEmpty then .none
  else Id.run do
    let ms := self.set.matchesCandidate (.new path)
    for i in ms.reverse do
      let glob := self.globs[i]!
      if !glob.isOnlyDir || isDir then
        return if glob.isWhitelist then .whitelist glob else .ignore glob
    return .none

/-- `strip`: drop a leading `./`, then the root and a following `/`, unless the root is `.` or
the path is a bare file name. -/
def strip (self : Gitignore) (path : String) : String :=
  let path := (Pathutil.stripPrefix "./" path).getD path
  if !Pathutil.isCurDir self.root && !Pathutil.isFileName path then
    match Pathutil.stripPrefix self.root path with
    | some p => (Pathutil.stripPrefix "/" p).getD p
    | none => path
  else path

/-- `matched`: is the path (a directory if `isDir`) ignored or whitelisted? -/
def matched (self : Gitignore) (path : String) (isDir : Bool) : Match Gitignore.Glob :=
  if self.isEmpty then .none else self.matchedStripped (self.strip path) isDir

/-- The stripped path, or Rust's assertion message if it is not under the root. -/
def stripUnderRoot (self : Gitignore) (path : String) : Except String String :=
  let p := self.strip path
  if p.startsWith "/" then .error "path is expected to be under the root" else .ok p

/-- `matched_path_or_any_parents`: the path, or else the nearest parent directory (up to the
root) that matches. Panics if the path is not under the root, as Rust does. -/
def matchedPathOrAnyParents (self : Gitignore) (path : String) (isDir : Bool) :
    Match Gitignore.Glob :=
  if self.isEmpty then .none
  else match self.stripUnderRoot path with
    | .error msg => panic! msg -- unreachable: the caller's precondition; Rust asserts it too
    | .ok path =>
      let rec up (p : String) : Match Gitignore.Glob :=
        match Pathutil.parent p with
        | none => .none
        | some parent => match self.matchedStripped parent true with
          -- A parent is shorter than its path: the guard always holds.
          | .none => if parent.utf8ByteSize < p.utf8ByteSize then up parent else .none
          | m => m
        termination_by p.utf8ByteSize
      match self.matchedStripped path isDir with
      | .none => up path
      | m => m

end Gitignore

namespace GitignoreBuilder

/-- `GitignoreBuilder::new`: paths are matched relative to `root` (a leading `./` is dropped). -/
def new (root : String) : GitignoreBuilder :=
  { builder := #[], root := (Pathutil.stripPrefix "./" root).getD root, globs := #[],
    isCaseInsensitive := false, allowsUnclosedClass := true }

/-- `build`. -/
def build (self : GitignoreBuilder) : Except Error Gitignore := do
  let nwhite := (self.globs.filter (·.isWhitelist)).size
  let set ← (Globset.GlobSetBuilder.build self.builder).mapError
    fun err => Error.glob none (toString err)
  return { set, root := self.root, globs := self.globs,
           numIgnores := self.globs.size - nwhite, numWhitelists := nwhite }

/-- `str::trim_right`: drop trailing Unicode `White_Space`. -/
private def trimRight (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile Bstr.ByteSlice.isWhiteSpace).reverse

/-- `add_line`: one line of a gitignore file, translated to a glob as gitignore(5) says. -/
def addLine (self : GitignoreBuilder) («from» : Option String) (line : String) :
    Except Error GitignoreBuilder := do
  if line.startsWith "#" then return self
  let mut line := if line.endsWith "\\ " then line else trimRight line
  if line.isEmpty then return self
  let original := line
  let mut isWhitelist := false
  let mut isOnlyDir := false
  let mut isAbsolute := false
  if line.startsWith "\\!" || line.startsWith "\\#" then
    line := (line.drop 1).toString
    isAbsolute := line.startsWith "/"
  else
    if line.startsWith "!" then
      isWhitelist := true
      line := (line.drop 1).toString
    if line.startsWith "/" then
      -- An anchored glob: wildcards may not match `/`, so it matches from the root only.
      line := (line.drop 1).toString
      isAbsolute := true
  -- A trailing `/` matches only directories and is not part of the glob (nor an escaping `\`
  -- before it, ripgrep issue 2236).
  if line.endsWith "/" then
    isOnlyDir := true
    line := (line.dropEnd 1).toString
    if line.endsWith "\\" then line := (line.dropEnd 1).toString
  let mut actual := line
  -- Without a `/` the glob may match at any depth: add `**/` unless it is already there.
  if !isAbsolute && !line.contains '/' then
    if !({ original, actual } : Gitignore.Glob).hasDoublestarPrefix then
      actual := "**/" ++ actual
  -- `/**` matches what is inside a directory, not the directory itself.
  if actual.endsWith "/**" then actual := actual ++ "/*"
  let glob : Gitignore.Glob := { «from», original, actual, isWhitelist, isOnlyDir }
  let parsed ← (Globset.GlobBuilder.build { glob := actual, opts := {
      literalSeparator := true, caseInsensitive := self.isCaseInsensitive,
      backslashEscape := true, allowUnclosedClass := self.allowsUnclosedClass } }).mapError
    fun err => Error.glob (some original) (toString err.kind)
  return { self with builder := self.builder.push parsed, globs := self.globs.push glob }

/-- `add_str` (test-only in Rust): every line of `gitignore`, stopping at the first error. -/
def addStr (self : GitignoreBuilder) («from» : Option String) (gitignore : String) :
    Except Error GitignoreBuilder :=
  (Bstr.ByteSlice.lines gitignore.toUTF8).foldlM (init := self) fun b l =>
    b.addLine «from» (String.fromUTF8? l |>.getD "")

/-- `add`: every line of the gitignore file at `path`, given its contents. Invalid lines are
skipped and reported together; a line that is not UTF-8 ends the file with an I/O error. -/
def add (self : GitignoreBuilder) (path : String) (contents : ByteArray) :
    GitignoreBuilder × Option Error := Id.run do
  let mut b := self
  let mut errs : PartialErrorBuilder := #[]
  let lines := Bstr.ByteSlice.lines contents
  for h : i in [0:lines.size] do
    let lineno := i + 1
    let some line := String.fromUTF8? lines[i]
      | errs := errs.push ((Error.io "stream did not contain valid UTF-8").tagged path lineno)
        break
    -- Like git, skip a byte-order mark at the start of the file.
    let line := if i == 0 then trimBom line else line
    match b.addLine (some path) line with
    | .ok b' => b := b'
    | .error err => errs := errs.push (err.tagged path lineno)
  return (b, errs.intoErrorOption)
where
  /-- `trim_start_matches("\u{feff}")`. -/
  trimBom (s : String) : String := String.ofList (s.toList.dropWhile (· == '﻿'))

/-- `case_insensitive`, for the globs added after it. -/
def caseInsensitive (self : GitignoreBuilder) (yes : Bool) : GitignoreBuilder :=
  { self with isCaseInsensitive := yes }

/-- `allow_unclosed_class` (default true). -/
def allowUnclosedClass (self : GitignoreBuilder) (yes : Bool) : GitignoreBuilder :=
  { self with allowsUnclosedClass := yes }

end GitignoreBuilder

/-- `expand_tilde`: replace every `~` in `path` by the home directory, if one is known. `home`
is an OS string, and Rust takes its `to_string_lossy`. -/
def expandTilde (home : Option String) (path : String) : String :=
  match home with
  | none => path
  | some home => path.replace "~" (Bstr.ByteSlice.toStrLossy (Os.encode home))

open RegexAutomata in
/-- The regex of `parse_excludes_file`. `none` cannot happen (Rust `unwrap`s). A function, as
Rust's lazy static is built at its first use: as a constant it was compiled when the program
started, on every run (PLAN.md P21.1). `parseExcludesFile` runs at most once a run. -/
private def excludesFileRe (_ : Unit) : Option Meta.Regex :=
  let syn : SyntaxConfig := { utf8 := false }
  let config : Config := { utf8Empty := false }
  (Meta.Regex.builder.«syntax» syn |>.configure config
    |>.build "(?im-u)^\\s*excludesfile\\s*=\\s*\"?\\s*(\\S+?)\\s*\"?\\s*$").toOption

open RegexAutomata in
/-- `parse_excludes_file`: git's `core.excludesFile` from a config file's raw contents, with
`~` expanded to `home`. A lazy regex, not an INI parser, exactly as in Rust. -/
def parseExcludesFile (home : Option String) (data : ByteArray) : Option String := do
  let re ← excludesFileRe ()
  let caps := re.captures (Input.new data) re.createCaptures
  let span ← caps.getGroup 1
  let candidate ← String.fromUTF8? (data.extract span.start span.end)
  return Os.decode (expandTilde home candidate).toUTF8

end Leangrep.Ignore

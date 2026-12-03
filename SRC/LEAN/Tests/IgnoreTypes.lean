import CODE.Leangrep.Globset.Api
import CODE.Leangrep.Ignore
import CODE.Leangrep.Ignore.Api
import CODE.Leangrep.Ignore.IO.Api
import CODE.Leangrep.Ignore.Overrides
import CODE.Leangrep.Ignore.Types
import Tests.Harness

/-!
Suite `ignore-types` (PLAN.md P1.7): `Match` and `Error` of `ripgrep/crates/ignore/src/lib.rs`;
the defaults of globset's `GlobOptions` (`glob.rs`), of dir.rs `IgnoreOptions` and of
`WalkBuilder` (`walk.rs`); the small methods of the boundary types. P8.2: the tests of
`overrides.rs` and `types.rs` (names kept), and checks of the `default_types.rs` table.
-/
namespace Tests.IgnoreTypes
open Leangrep
open Leangrep.Ignore (Match Error IgnoreOptions WalkConfig DirEntry)

def matchChecks : TestM Unit := do
  let n : Match Nat := .none
  let i : Match Nat := .ignore 1
  let w : Match Nat := .whitelist 2
  -- is_none, is_ignore, is_whitelist
  checkEq "none is_none" n.isNone true
  checkEq "ignore is_none" i.isNone false
  checkEq "whitelist is_none" w.isNone false
  checkEq "none is_ignore" n.isIgnore false
  checkEq "ignore is_ignore" i.isIgnore true
  checkEq "whitelist is_ignore" w.isIgnore false
  checkEq "none is_whitelist" n.isWhitelist false
  checkEq "ignore is_whitelist" i.isWhitelist false
  checkEq "whitelist is_whitelist" w.isWhitelist true
  -- invert
  checkEq "invert none" n.invert .none
  checkEq "invert ignore" i.invert (.whitelist 1)
  checkEq "invert whitelist" w.invert (.ignore 2)
  -- inner
  checkEq "inner none" n.inner none
  checkEq "inner ignore" i.inner (some 1)
  checkEq "inner whitelist" w.inner (some 2)
  -- map
  checkEq "map none" (n.map (· * 10)) .none
  checkEq "map ignore" (i.map (· * 10)) (.ignore 10)
  checkEq "map whitelist" (w.map toString) (.whitelist "2")
  -- or: self unless it is none
  checkEq "none or ignore" (n.or i) i
  checkEq "none or none" (n.or .none) .none
  checkEq "ignore or whitelist" (i.or w) i
  checkEq "whitelist or ignore" (w.or i) w

def errorChecks : TestM Unit := do
  let io := Error.io "no such file"
  let g := Error.glob (some "a[") "unclosed character class; missing ']'"
  checkEq "io is_io" io.isIo true
  checkEq "glob is_io" g.isIo false
  checkEq "partial of one io is_io" (Error.partial #[io]).isIo true
  checkEq "partial of two io is_io" (Error.partial #[io, io]).isIo false
  checkEq "with_path io is_io" (Error.withPath "x" io).isIo true
  checkEq "partial is_partial" (Error.partial #[g]).isPartial true
  checkEq "tagged partial is_partial" ((Error.partial #[g]).tagged "f" 3).isPartial true
  checkEq "io is_partial" io.isPartial false
  checkEq "io_error" (Error.withDepth 2 io).ioError (some "no such file")
  checkEq "io_error of glob" g.ioError none
  checkEq "depth" (Error.withPath "p" (Error.withDepth 4 io)).depth (some 4)
  checkEq "depth outside with_path" (Error.withLineNumber 1 (Error.withDepth 4 io)).depth none
  -- tagged: line number, then path unless the path is empty.
  checkEq "tagged" (g.tagged ".gitignore" 7) (.withPath ".gitignore" (.withLineNumber 7 g))
  checkEq "tagged empty path" (g.tagged "" 7) (.withLineNumber 7 g)
  checkEq "display tagged" (toString (g.tagged ".gitignore" 7))
    ".gitignore: line 7: error parsing glob 'a[': unclosed character class; missing ']'"
  checkEq "display glob without glob" (toString (Error.glob none "bad")) "bad"
  checkEq "display partial" (toString (Error.partial #[io, .invalidDefinition]))
    "no such file\ninvalid definition (format is type:glob, e.g., html:*.html)"
  checkEq "display with_depth" (toString (Error.withDepth 1 io)) "no such file"
  checkEq "display loop" (toString (Error.loop "/a" "/a/b/c"))
    "File system loop found: /a/b/c points to an ancestor /a"
  checkEq "display unrecognized type" (toString (Error.unrecognizedFileType "foo"))
    "unrecognized file type: foo"

def globsetChecks : TestM Unit := do
  -- glob.rs `GlobOptions::default` on Unix.
  let o : Globset.GlobOptions := {}
  checkEq "case_insensitive" o.caseInsensitive false
  checkEq "literal_separator" o.literalSeparator false
  checkEq "backslash_escape" o.backslashEscape true
  checkEq "empty_alternates" o.emptyAlternates false
  checkEq "allow_unclosed_class" o.allowUnclosedClass false
  -- lib.rs `Display` of `ErrorKind` and `Error`.
  checkEq "invalid range" (toString (Globset.ErrorKind.invalidRange 'z' 'a'))
    "invalid range; 'z' > 'a'"
  checkEq "invalid range description" (Globset.ErrorKind.invalidRange 'z' 'a').description
    "invalid character range"
  checkEq "dangling escape" (toString Globset.ErrorKind.danglingEscape) "dangling '\\'"
  checkEq "error with glob" (toString ({ glob := some "a{", kind := .unclosedAlternates } : Globset.Error))
    "error parsing glob 'a{': unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
  checkEq "error without glob" (toString ({ glob := none, kind := .regex "boom" } : Globset.Error))
    "boom"

def walkConfigChecks : TestM Unit := do
  -- dir.rs `IgnoreBuilder::new`.
  let i : IgnoreOptions := {}
  checkEq "hidden" i.hidden true
  checkEq "ignore" i.ignore true
  checkEq "parents" i.parents true
  checkEq "git_global" i.gitGlobal true
  checkEq "git_ignore" i.gitIgnore true
  checkEq "git_exclude" i.gitExclude true
  checkEq "ignore_case_insensitive" i.ignoreCaseInsensitive false
  checkEq "require_git" i.requireGit true
  -- walk.rs `WalkBuilder::empty`.
  let c : WalkConfig := {}
  checkEq "paths" c.paths #[]
  checkEq "max_depth" c.maxDepth none
  checkEq "min_depth" c.minDepth none
  checkEq "max_filesize" c.maxFilesize none
  checkEq "follow_links" c.followLinks false
  checkEq "skip" c.skipStdout false
  checkEq "sorter" c.sortByFileName false
  checkEq "add_ignore" c.ignoreFiles #[]
  checkEq "custom_ignore_filenames" c.customIgnoreFilenames #[]
  checkEq "global_gitignores_relative_to" c.currentDir none
  checkEq "filter" c.filter.isNone true
  checkEq "ig_builder options" c.ignore i
  -- The depth setters keep min_depth <= max_depth.
  checkEq "max_depth set" (c.setMaxDepth (some 3)).maxDepth (some 3)
  checkEq "max_depth raised to min" ((c.setMinDepth (some 5)).setMaxDepth (some 2)).maxDepth (some 5)
  checkEq "min_depth lowered to max" ((c.setMaxDepth (some 2)).setMinDepth (some 5)).minDepth (some 2)
  checkEq "max_depth cleared" ((c.setMinDepth (some 5)).setMaxDepth none).maxDepth none
  checkEq "min_depth below max" ((c.setMaxDepth (some 5)).setMinDepth (some 1)).minDepth (some 1)
  let off := c.standardFilters false
  checkEq "standard_filters off"
    [off.ignore.hidden, off.ignore.parents, off.ignore.ignore, off.ignore.gitIgnore,
     off.ignore.gitGlobal, off.ignore.gitExclude] [false, false, false, false, false, false]
  checkEq "standard_filters leaves require_git" off.ignore.requireGit true
  checkEq "standard_filters on" (off.standardFilters true).ignore i

def boundaryTypeChecks : TestM Unit := do
  let d := DirEntry.stdin
  checkEq "stdin path" d.path "<stdin>"
  checkEq "stdin is_stdin" d.isStdin true
  checkEq "stdin depth" d.depth 0
  checkEq "stdin file_type" d.fileType none
  checkEq "stdin is_dir" d.isDir false
  checkEq "dir is_dir" ({ path := "a", fileType := some .dir, depth := 1 } : DirEntry).isDir true
  let glob (actual : String) : Ignore.Gitignore.Glob := { original := actual, actual }
  checkEq "doublestar prefix" (glob "**/foo").hasDoublestarPrefix true
  checkEq "doublestar alone" (glob "**").hasDoublestarPrefix true
  checkEq "no doublestar prefix" (glob "foo/**").hasDoublestarPrefix false
  let rust : Ignore.Types.FileTypeDef := { name := "rust", globs := #["*.rs"] }
  checkEq "file_type_def matched" (Ignore.Types.Glob.matched rust).fileTypeDef (some rust)
  checkEq "file_type_def unmatched" Ignore.Types.Glob.unmatchedIgnore.fileTypeDef none

/-! ## overrides.rs (P8.2) -/

def ROOT : String := "/home/andrew/foo"

def ov (globs : List String) : Except Error Ignore.Override := do
  let b ← globs.foldlM (·.add ·) (Ignore.OverrideBuilder.new ROOT)
  b.build

/-- Each `(path, is_dir, kind)` of one Rust test: kind is `n`one, `i`gnore or `w`hitelist. -/
def ovCase (test : String) (o : Except Error Ignore.Override)
    (cases : List (String × Bool × Char)) : TestM Unit := do
  match o with
  | .error e => fail test s!"build failed: {e}"
  | .ok o =>
    for (path, isDir, kind) in cases do
      let m := o.matched path isDir
      let ok := match kind with
        | 'n' => m.isNone | 'i' => m.isIgnore | _ => m.isWhitelist
      check s!"{test} {path} {isDir}" ok s!"got {repr m}, want {kind}"

def overrideChecks : TestM Unit := do
  ovCase "empty" (ov []) [("a.foo", false, 'n'), ("a", false, 'n'), ("", false, 'n')]
  ovCase "simple" (ov ["*.foo", "!*.bar"])
    [("a.foo", false, 'w'), ("a.foo", true, 'w'), ("a.rs", false, 'i'), ("a.rs", true, 'n'),
     ("a.bar", false, 'i'), ("a.bar", true, 'i')]
  ovCase "only_ignores" (ov ["!*.bar"])
    [("a.rs", false, 'n'), ("a.rs", true, 'n'), ("a.bar", false, 'i'), ("a.bar", true, 'i')]
  ovCase "precedence" (ov ["*.foo", "!*.bar.foo"])
    [("a.foo", false, 'w'), ("a.baz", false, 'i'), ("a.bar.foo", false, 'i')]
  ovCase "gitignore" (ov ["/foo", "bar/*.rs", "baz/**"])
    [("bar/lib.rs", false, 'w'), ("bar/wat/lib.rs", false, 'i'), ("wat/bar/lib.rs", false, 'i'),
     ("foo", false, 'w'), ("wat/foo", false, 'i'), ("baz", false, 'i'), ("baz/a", false, 'w'),
     ("baz/a/b", false, 'w')]
  ovCase "allow_directories" (ov ["*.rs"])
    [("foo.rs", false, 'w'), ("foo.c", false, 'i'), ("foo", false, 'i'), ("foo", true, 'n'),
     ("src/foo.rs", false, 'w'), ("src/foo.c", false, 'i'), ("src/foo", false, 'i'),
     ("src/foo", true, 'n')]
  ovCase "absolute_path" (ov ["!/bar"]) [("./foo/bar", false, 'n')]
  ovCase "case_insensitive" ((Ignore.OverrideBuilder.new ROOT |>.caseInsensitive true).add "*.html" >>= (·.build))
    [("foo.html", false, 'w'), ("foo.HTML", false, 'w'), ("foo.htm", false, 'i'),
     ("foo.HTM", false, 'i')]
  ovCase "default_case_sensitive" ((Ignore.OverrideBuilder.new ROOT).add "*.html" >>= (·.build))
    [("foo.html", false, 'w'), ("foo.HTML", false, 'i'), ("foo.htm", false, 'i'),
     ("foo.HTM", false, 'i')]
  -- Extras: counts are swapped relative to the inner gitignore, the reported glob, errors.
  match ov ["*.foo", "!*.bar", "!*.baz"] with
  | .ok o =>
    checkEq "num_whitelists" o.numWhitelists 1
    checkEq "num_ignores" o.numIgnores 2
    checkEq "path" o.path ROOT
    checkEq "matched glob" ((o.matched "a.foo" false).inner.map fun
      | .matched g => g.original | .unmatchedIgnore => "") (some "*.foo")
    checkEq "unmatched glob" (o.matched "a.c" false) (.ignore .unmatchedIgnore)
  | .error e => fail "override counts" (toString e)
  checkEq "empty override is_empty" Ignore.Override.empty.isEmpty true
  check "unclosed class is an error" ((Ignore.OverrideBuilder.new ROOT).add "[abc" matches .error _)
  check "unclosed class allowed"
    (((Ignore.OverrideBuilder.new ROOT).allowUnclosedClass true).add "[abc" matches .ok _)

/-! ## types.rs (P8.2) -/

def types : List String :=
  ["html:*.html", "html:*.htm", "rust:*.rs", "js:*.js", "py:*.py", "python:*.py",
   "foo:*.{rs,foo}", "combo:include:html,rust"]

/-- `matched!`: `want` is whether the path is not ignored. -/
def matchedCase (name : String) (sel selnot : List String) (path : String) (want : Bool) :
    TestM Unit :=
  let built : Except Error Ignore.Types := do
    let b ← types.foldlM (·.addDef ·) Ignore.TypesBuilder.new
    let b := sel.foldl (·.select ·) b
    (selnot.foldl (·.negate ·) b).build
  match built with
  | .ok t => checkEq name (!(t.matched path false).isIgnore) want
  | .error e => fail name (toString e)

def typesChecks : TestM Unit := do
  matchedCase "match1" ["rust"] [] "lib.rs" true
  matchedCase "match2" ["html"] [] "index.html" true
  matchedCase "match3" ["html"] [] "index.htm" true
  matchedCase "match4" ["html", "rust"] [] "main.rs" true
  matchedCase "match5" [] [] "index.html" true
  matchedCase "match6" [] ["rust"] "index.html" true
  matchedCase "match7" ["foo"] ["rust"] "main.foo" true
  matchedCase "match8" ["combo"] [] "index.html" true
  matchedCase "match9" ["combo"] [] "lib.rs" true
  matchedCase "match10" ["py"] [] "main.py" true
  matchedCase "match11" ["python"] [] "main.py" true
  matchedCase "matchnot1" ["rust"] [] "index.html" false
  matchedCase "matchnot2" [] ["rust"] "main.rs" false
  matchedCase "matchnot3" ["foo"] ["rust"] "main.rs" false
  matchedCase "matchnot4" ["rust"] ["foo"] "main.rs" false
  matchedCase "matchnot5" ["rust"] ["foo"] "main.foo" false
  matchedCase "matchnot6" ["combo"] [] "leftpad.js" false
  matchedCase "matchnot7" ["py"] [] "index.html" false
  matchedCase "matchnot8" ["python"] [] "doc.md" false
  -- test_invalid_defs
  match types.foldlM (·.addDef ·) Ignore.TypesBuilder.new with
  | .error e => fail "test_invalid_defs" (toString e)
  | .ok b =>
    let original := b.definitions
    for d in ["combo:include:html,qwerty", "combo:foobar:html,rust", ""] do
      match b.addDef d with
      | .error _ => pass
      | .ok b' =>
        fail s!"test_invalid_defs {d}" "accepted"
        checkEq s!"test_invalid_defs {d} unchanged" b'.definitions original
    -- Extras: definitions are sorted, includes copy globs, names are checked.
    checkEq "definitions names" (b.definitions.map (·.name))
      #["combo", "foo", "html", "js", "py", "python", "rust"]
    checkEq "combo globs" (b.definitions[0]!.globs) #["*.htm", "*.html", "*.rs"]
    check "name with dash" (b.add "a-b" "*.x" matches .error .invalidDefinition)
    check "name all" (b.add "all" "*.x" matches .error .invalidDefinition)
    check "unicode name" (b.add "ñandú٣" "*.x" matches .ok _)
    check "empty glob" (b.addDef "x:" matches .error .invalidDefinition)
    check "unknown selection" ((b.select "qwerty").build matches .error (.unrecognizedFileType "qwerty"))
    check "bad glob" (((b.add "bad" "a[").bind (·.select "bad" |>.build)) matches .error (.glob (some "a[") _))
    match (b.select "rust").build with
    | .ok t =>
      checkEq "len" t.len 1
      checkEq "is_empty" t.isEmpty false
      checkEq "directory" (t.matched "src" true) .none
      checkEq "reported def" ((t.matched "x/lib.rs" false).inner.bind (·.fileTypeDef) |>.map (·.name))
        (some "rust")
      checkEq "no file name" (t.matched "x/.." false) (.ignore .unmatchedIgnore)
      checkEq "literal separator" (t.matched "a/b.rs" false).isWhitelist true
    | .error e => fail "select rust" (toString e)
    match (b.select "all").build with
    | .ok t => checkEq "select all" t.len 7
    | .error e => fail "select all" (toString e)
    match ((b.clear "rust").select "rust").build with
    | .ok _ => fail "clear" "rust still defined"
    | .error _ => pass
  checkEq "empty types" (Ignore.Types.empty.matched "a.rs" false) .none

/-! ## default_types.rs (P8.2) -/

def defaultTypesChecks : TestM Unit := do
  let table := Ignore.DefaultTypes.DEFAULT_TYPES
  checkEq "DEFAULT_TYPES entries" table.size 219
  checkEq "DEFAULT_TYPES globs" (table.foldl (· + ·.2.size) 0) 594
  -- default_types_are_sorted, default_types_aliases_are_sorted
  let firsts := table.map (·.1[0]!)
  check "default_types_are_sorted" ((firsts.toList.zip firsts.toList.tail).all fun (a, b) => a < b)
  check "default_types_aliases_are_sorted" (table.all fun (n, _) =>
    (n.toList.zip n.toList.tail).all fun (a, b) => a ≤ b)
  let b := Ignore.TypesBuilder.new.addDefaults
  let globsOf (n : String) := (b.definitions.find? (·.name == n)).map (·.globs)
  checkEq "rust globs" (globsOf "rust") (some #["*.rs"])
  checkEq "lean globs" (globsOf "lean") (some #["*.lean"])
  checkEq "txt globs" (globsOf "txt") (some #["*.txt"])
  checkEq "js globs" (globsOf "js") (some #["*.cjs", "*.js", "*.jsx", "*.mjs", "*.vue"])
  checkEq "json globs" (globsOf "json") (some #["*.json", "*.sarif", "composer.lock"])
  checkEq "toml globs" (globsOf "toml") (some #["*.toml", "Cargo.lock"])
  checkEq "py and python alike" (globsOf "py") (globsOf "python")
  checkEq "py globs" (globsOf "py") (some #["*.py", "*.pyi"])
  checkEq "md and markdown alike" (globsOf "md") (globsOf "markdown")
  checkEq "unknown type" (globsOf "qwerty") none
  -- Matching with the defaults.
  let sel (names : List String) := (names.foldl (·.select ·) b).build
  let isW (names : List String) (path : String) := match sel names with
    | .ok t => (t.matched path false).isWhitelist
    | .error _ => false
  check "make Makefile" (isW ["make"] "src/Makefile")
  check "make GNUmakefile" (isW ["make"] "GNUmakefile")
  check "c header" (isW ["c"] "x.H")
  check "cpp hpp" (isW ["cpp"] "x.hpp")
  check "sh .profile" (isW ["sh"] ".profile")
  check "rust not c" (!isW ["rust"] "x.c")
  check "select all" (isW ["all"] "lib.rs")

def run : TestM Unit := do
  matchChecks
  errorChecks
  globsetChecks
  walkConfigChecks
  boundaryTypeChecks
  overrideChecks
  typesChecks
  defaultTypesChecks

end Tests.IgnoreTypes

import Leangrep.Globset.Api
import Leangrep.Ignore
import Leangrep.Ignore.Api
import Leangrep.Ignore.IO.Api
import Tests.Harness

/-!
Suite `ignore-types` (PLAN.md P1.7): `Match` and `Error` of `ripgrep/crates/ignore/src/lib.rs`;
the defaults of globset's `GlobOptions` (`glob.rs`), of dir.rs `IgnoreOptions` and of
`WalkBuilder` (`walk.rs`); the small methods of the boundary types. P8.2 adds the overrides
and file type tests to this suite.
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

def run : TestM Unit := do
  matchChecks
  errorChecks
  globsetChecks
  walkConfigChecks
  boundaryTypeChecks

end Tests.IgnoreTypes

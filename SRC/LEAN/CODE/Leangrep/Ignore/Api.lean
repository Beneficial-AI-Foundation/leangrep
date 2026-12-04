import Std.Data.HashMap
import CODE.Leangrep.Ignore

/-!
The contract of the pure half of the ignore port (PLAN.md Phase 1): the values a match reports
(`gitignore::Glob`, `overrides::Glob`, `types::Glob`, `FileTypeDef`, dir.rs `IgnoreMatch`),
the directory matcher's options with Rust's defaults, the file-system interface it reads
through, and `Api`, whose fields are the functions of `gitignore.rs`, `overrides.rs`,
`types.rs` and `dir.rs` that the walker and ripgrep call. Tasks P8.1 to P8.5 define
`Ignore.api`. The walker's contract is in the I/O half of the crate, next to this file.

Names (D-021): each module's main type takes the module's place, so `gitignore::Glob` is
`Gitignore.Glob`, `types::FileTypeDef` is `Types.FileTypeDef`, and `overrides::Glob` is
`Override.Glob` (the module `overrides` is named after its type `Override`).

Reading files. A gitignore builder takes a file's contents, read by its caller (Rust's
`GitignoreBuilder::add` opens the file itself). The directory matcher also probes for `.git`
and `.jj` and resolves git worktrees, so it reads through `FileSystem m`, a class of actions in
the caller's monad, as the searcher reads through `Reader` (D-005): the walker (P8.5) runs it
in the I/O monad; tests can use an in-memory tree. The global gitignore (`Gitignore::global`, which
reads git's configuration and the environment) is read by the I/O layer (P8.4) and handed to
`DirApi.build` in `IgnoreBuilder.gitGlobal`.

`Api` takes the types later tasks define as parameters (D-021): `Gitignore` and
`GitignoreBuilder` (P8.1), `Override`, `OverrideBuilder`, `Types` and `TypesBuilder` (P8.2),
and the directory matcher `Ignore` (P8.3).

Deliberate differences from Rust:
- Matches return values, not references (`Match Gitignore.Glob` for `Match<&Glob>`).
- Builders are values: each setter returns the new builder.
- `Ignore::add_child_with_entries` (fewer probes, same matchers) and the cache of compiled
  parent matchers are not part of the contract; both only save work.
-/
namespace Leangrep.Ignore

/-- `gitignore::Glob`: one glob of a gitignore file, as reported by a match. -/
structure Gitignore.Glob where
  /-- The file the glob came from, if any. -/
  «from» : Option String := none
  /-- The glob as written in the file. -/
  original : String
  /-- The glob actually compiled, after gitignore's rewriting. -/
  actual : String
  isWhitelist : Bool := false
  /-- The glob ended with `/`, so it matches only directories. -/
  isOnlyDir : Bool := false
  deriving BEq, Repr, Inhabited

/-- Does the compiled glob have a `**/` prefix? -/
def Gitignore.Glob.hasDoublestarPrefix (g : Gitignore.Glob) : Bool :=
  g.actual.startsWith "**/" || g.actual == "**"

/-- `overrides::Glob`: which override glob matched. -/
inductive Override.Glob where
  /-- No glob matched, but whitelist globs exist, so the path is ignored. -/
  | unmatchedIgnore
  | matched (glob : Gitignore.Glob)
  deriving BEq, Repr, Inhabited

/-- `types::FileTypeDef`: a file type's name and globs. -/
structure Types.FileTypeDef where
  name : String
  globs : Array String
  deriving BEq, Repr, Inhabited

/-- `types::Glob`: which file type matched. -/
inductive Types.Glob where
  /-- No type matched, but a type was selected, so the path is ignored. -/
  | unmatchedIgnore
  | matched («def» : Types.FileTypeDef)
  deriving BEq, Repr, Inhabited

/-- `file_type_def`: the definition that matched, if one did. -/
def Types.Glob.fileTypeDef : Types.Glob → Option Types.FileTypeDef
  | .unmatchedIgnore => none
  | .matched d => some d

/-- dir.rs `IgnoreMatch`: which matcher of the directory matcher decided. -/
inductive IgnoreMatch where
  | «override» (glob : Override.Glob)
  | gitignore (glob : Gitignore.Glob)
  | types (glob : Types.Glob)
  /-- The path is hidden and hidden files are ignored. -/
  | hidden
  deriving BEq, Repr, Inhabited

/-- dir.rs `IgnoreOptions`, with the defaults of `IgnoreBuilder::new`. -/
structure IgnoreOptions where
  /-- Ignore hidden files and directories. -/
  hidden : Bool := true
  /-- Read `.ignore` files. -/
  ignore : Bool := true
  /-- Read ignore files in the parent directories of each path walked. -/
  parents : Bool := true
  /-- Read git's global gitignore file. -/
  gitGlobal : Bool := true
  /-- Read `.gitignore` files. -/
  gitIgnore : Bool := true
  /-- Read `.git/info/exclude` files. -/
  gitExclude : Bool := true
  /-- Match the globs of ignore files case-insensitively. -/
  ignoreCaseInsensitive : Bool := false
  /-- Apply git's rules only inside a git repository. -/
  requireGit : Bool := true
  deriving BEq, Repr, Inhabited

/-- dir.rs `IgnoreBuilder`: what the root directory matcher is built from. -/
structure IgnoreBuilder (Gitignore Override Types : Type) where
  overrides : Override
  types : Types
  /-- Matchers of the files given to `WalkBuilder::add_ignore`, lowest precedence first. -/
  explicitIgnores : Array Gitignore := #[]
  /-- Extra ignore file names (rg's `.rgignore`), lowest precedence first. -/
  customIgnoreFilenames : Array String := #[]
  /-- `global_gitignores_relative_to`: the directory the global and explicit gitignores
  match relative to; `none` when it is unknown. -/
  currentDir : Option String := none
  /-- The global gitignore matcher, read by the I/O layer: empty unless `opts.gitGlobal` and
  `currentDir` is known (`build_with_cwd`). -/
  gitGlobal : Gitignore
  opts : IgnoreOptions := {}

/-- What a path is, following symbolic links (Rust's `fs::metadata(p).file_type()`). -/
inductive FileKind where
  | file
  | dir
  | other
  deriving BEq, Repr, Inhabited

/-- The file-system reads of the directory matcher, in the monad `m`. Errors are messages. -/
class FileSystem (m : Type → Type) where
  /-- A file's bytes (Rust opens it and reads its lines). -/
  readFile : String → m (Except String ByteArray)
  /-- What the path is, or `none` if its metadata cannot be read (it does not exist). -/
  fileKind : String → m (Option FileKind)
  /-- `Path::canonicalize`. -/
  canonicalize : String → m (Except String String)

/-- The functions of `gitignore.rs`. (In the `Api` structures a type parameter hides the
namespace of the same name, so the reported values are written `Ignore.Gitignore.Glob`.) -/
structure GitignoreApi (Gitignore GitignoreBuilder : Type) where
  /-- `Gitignore::empty`: matches nothing; its path is empty. -/
  empty : Gitignore
  /-- `GitignoreBuilder::new`: paths are matched relative to this root. -/
  builderNew : String → GitignoreBuilder
  /-- `case_insensitive`, for the globs added after it. -/
  caseInsensitive : GitignoreBuilder → Bool → GitignoreBuilder
  /-- `allow_unclosed_class` (default true). -/
  allowUnclosedClass : GitignoreBuilder → Bool → GitignoreBuilder
  /-- `add_line`: one line of a gitignore file, and the file it came from. -/
  addLine : GitignoreBuilder → Option String → String → Except Error GitignoreBuilder
  /-- `add`: every line of the file at this path, given its contents. The builder keeps the
  valid lines; the error, if any, collects the invalid ones. -/
  add : GitignoreBuilder → String → ByteArray → GitignoreBuilder × Option Error
  /-- `GitignoreBuilder::build`. -/
  build : GitignoreBuilder → Except Error Gitignore
  /-- `Gitignore::path`: the root. -/
  path : Gitignore → String
  isEmpty : Gitignore → Bool
  /-- `len`: the number of globs. -/
  len : Gitignore → Nat
  numIgnores : Gitignore → Nat
  numWhitelists : Gitignore → Nat
  /-- `matched path is_dir`. -/
  matched : Gitignore → String → Bool → Match Ignore.Gitignore.Glob
  /-- `matched_path_or_any_parents path is_dir`: the path or, failing that, the nearest
  parent directory that matches. -/
  matchedPathOrAnyParents : Gitignore → String → Bool → Match Ignore.Gitignore.Glob

/-- The functions of `overrides.rs`. -/
structure OverrideApi (Override OverrideBuilder : Type) where
  /-- `Override::empty`. -/
  empty : Override
  /-- `OverrideBuilder::new`: globs match relative to this directory. -/
  builderNew : String → OverrideBuilder
  /-- `add`: a glob with gitignore syntax, `!` meaning "ignore". -/
  add : OverrideBuilder → String → Except Error OverrideBuilder
  /-- `case_insensitive`, for the globs added after it. -/
  caseInsensitive : OverrideBuilder → Bool → OverrideBuilder
  /-- `allow_unclosed_class` (default false). -/
  allowUnclosedClass : OverrideBuilder → Bool → OverrideBuilder
  build : OverrideBuilder → Except Error Override
  path : Override → String
  isEmpty : Override → Bool
  numIgnores : Override → Nat
  numWhitelists : Override → Nat
  /-- `matched path is_dir`. -/
  matched : Override → String → Bool → Match Ignore.Override.Glob

/-- The functions of `types.rs`. -/
structure TypesApi (Types TypesBuilder : Type) where
  /-- `Types::empty`. -/
  empty : Types
  /-- `TypesBuilder::new`: no definitions. -/
  builderNew : TypesBuilder
  /-- `add_defaults`: the definitions of `default_types.rs`. -/
  addDefaults : TypesBuilder → TypesBuilder
  /-- `add name glob`. -/
  add : TypesBuilder → String → String → Except Error TypesBuilder
  /-- `add_def`: `name:glob` or `name:include:name,...`. -/
  addDef : TypesBuilder → String → Except Error TypesBuilder
  /-- `select` (`all` selects every defined type). -/
  select : TypesBuilder → String → TypesBuilder
  /-- `negate` (`all` negates every defined type). -/
  negate : TypesBuilder → String → TypesBuilder
  /-- `clear`: remove the type's definitions. -/
  clear : TypesBuilder → String → TypesBuilder
  build : TypesBuilder → Except Error Types
  isEmpty : Types → Bool
  /-- `len`: the number of selections. -/
  len : Types → Nat
  /-- `definitions`: sorted by name, each with its globs sorted. -/
  definitions : Types → Array Ignore.Types.FileTypeDef
  /-- `matched path is_dir`. -/
  matched : Types → String → Bool → Match Ignore.Types.Glob

/-- The functions of dir.rs (crate-private in Rust) that the walker calls. -/
structure DirApi (Gitignore Override Types Ignore : Type) where
  /-- `IgnoreBuilder::build_with_cwd`: the root matcher, which matches nothing until
  directories are added. -/
  build : IgnoreBuilder Gitignore Override Types → Ignore
  /-- `add_parents`: read the ignore files of the path's parent directories. The map is
  dir.rs's `compiled` (P12.13, PR-10): parents already in it are not read again, and it comes
  back with the ones this call added. Keyed by canonical path, for one root matcher. -/
  addParents : {m : Type → Type} → [Monad m] → [FileSystem m] →
    Ignore → String → Std.HashMap String Ignore →
      m (Ignore × Option Error × Std.HashMap String Ignore)
  /-- `add_child`: read the ignore files of this directory. -/
  addChild : {m : Type → Type} → [Monad m] → [FileSystem m] →
    Ignore → String → m (Ignore × Option Error)
  /-- `parent`: the matcher of the enclosing directory, if any. -/
  parent : Ignore → Option Ignore
  isRoot : Ignore → Bool
  /-- `matched_dir_entry` for the entry at this path, `true` if it is a directory: rg's
  precedence of overrides, ignore files, file types and hidden files. -/
  matchedDirEntry : Ignore → String → Bool → Match IgnoreMatch

/-- The pure functions of the ignore crate. -/
structure Api (Gitignore GitignoreBuilder Override OverrideBuilder Types TypesBuilder
    Ignore : Type) where
  gitignore : GitignoreApi Gitignore GitignoreBuilder
  overrides : OverrideApi Override OverrideBuilder
  types : TypesApi Types TypesBuilder
  dir : DirApi Gitignore Override Types Ignore

end Leangrep.Ignore

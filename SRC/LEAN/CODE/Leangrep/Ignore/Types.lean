import Std.Data.TreeMap
import CODE.Leangrep.Ignore.Api
import CODE.Leangrep.Ignore.Pathutil
import CODE.Leangrep.Ignore.DefaultTypes
import CODE.Leangrep.Globset
import CODE.Leangrep.RegexSyntax.Ast.Parse

/-!
Port of `ripgrep/crates/ignore/src/types.rs` (PLAN.md P8.2): `Types` and `TypesBuilder`.
`Types.Glob` and `Types.FileTypeDef` are in `Ignore/Api.lean` (P1.7).

Deliberate differences from Rust:
- The builder's definitions are a `Std.TreeMap` by name, not a `HashMap`. So `select "all"` and
  `negate "all"` push the types in name order, where Rust's order is the hash map's (random).
  The order only decides which definition a match reports when two selected types share a glob.
- `select`, `negate`, `clear` and `add_defaults` return the new builder; `add` and `add_def`
  return it in `Except`.
- The pool of match vectors is not ported: `GlobSet.matchesCandidate` returns a fresh array.
-/
namespace Leangrep.Ignore

/-- `Selection`: a type the user selected (`-t`) or negated (`-T`). -/
inductive Types.Selection (T : Type) where
  | select (name : String) (inner : T)
  | negate (name : String) (inner : T)
  deriving Inhabited

namespace Types.Selection

def isNegated : Selection T → Bool
  | .select .. => false
  | .negate .. => true

def name : Selection T → String
  | .select n _ | .negate n _ => n

def map (f : T → U) : Selection T → Selection U
  | .select n x => .select n (f x)
  | .negate n x => .negate n (f x)

def inner : Selection T → T
  | .select _ x | .negate _ x => x

end Types.Selection

/-- `Types`: a file type matcher. -/
structure Types where
  /-- Every definition, sorted by name. -/
  defs : Array Types.FileTypeDef
  selections : Array (Types.Selection Types.FileTypeDef)
  /-- At least one selection is `select`: then an unmatched file is ignored. -/
  hasSelected : Bool
  /-- For each glob of `set`: its selection, and its index in that definition's globs. -/
  globToSelection : Array (Nat × Nat)
  set : Globset.GlobSet
  deriving Inhabited

/-- `TypesBuilder`. -/
structure TypesBuilder where
  types : Std.TreeMap String Types.FileTypeDef compare := {}
  selections : Array (Types.Selection Unit) := #[]
  deriving Inhabited

namespace Types

/-- `Types::empty`: no definitions, matches nothing. -/
def empty : Types :=
  { defs := #[], selections := #[], hasSelected := false, globToSelection := #[], set := .empty }

/-- `is_empty`: no selections. -/
def isEmpty (self : Types) : Bool := self.selections.isEmpty

/-- `len`: the number of selections. -/
def len (self : Types) : Nat := self.selections.size

/-- `definitions`: sorted by name, each with its globs sorted. -/
def definitions (self : Types) : Array FileTypeDef := self.defs

/-- `matched`: whitelisted if the file name matches a selected type, ignored if it matches a
negated one (the last matching glob wins), and ignored if a type is selected and none matches.
Directories never match. -/
def matched (self : Types) (path : String) (isDir : Bool) : Match Types.Glob :=
  if isDir || self.set.isEmpty then .none
  else match Pathutil.fileName path with
    | none => if self.hasSelected then .ignore .unmatchedIgnore else .none
    | some name =>
      match (self.set.matchesCandidate (.new name)).back? with
      | some i =>
        let sel := self.selections[self.globToSelection[i]!.1]!
        let glob := Types.Glob.matched sel.inner
        if sel.isNegated then .ignore glob else .whitelist glob
      | none => if self.hasSelected then .ignore .unmatchedIgnore else .none

end Types

namespace TypesBuilder
open Types (FileTypeDef Selection)

/-- `TypesBuilder::new`: no definitions. -/
def new : TypesBuilder := {}

/-- `definitions`: sorted by name, each with its globs sorted. -/
def definitions (self : TypesBuilder) : Array FileTypeDef :=
  self.types.values.toArray.map fun d => { d with globs := d.globs.qsort (· < ·) }

/-- `build`: compile the globs of every selected type. -/
def build (self : TypesBuilder) : Except Error Types := do
  let mut selections := #[]
  let mut globToSelection := #[]
  let mut buildSet : Globset.GlobSetBuilder := #[]
  for h : isel in [0:self.selections.size] do
    let selection := self.selections[isel]
    let some d := self.types.get? selection.name
      | throw (.unrecognizedFileType selection.name)
    for h : iglob in [0:d.globs.size] do
      let glob := d.globs[iglob]
      let g ← (Globset.GlobBuilder.build { glob, opts := { literalSeparator := true } }).mapError
        fun err => Error.glob (some glob) (toString err.kind)
      buildSet := buildSet.push g
      globToSelection := globToSelection.push (isel, iglob)
    selections := selections.push (selection.map fun _ => d)
  let set ← buildSet.build.mapError fun err => Error.glob none (toString err)
  return { defs := self.definitions, selections,
           hasSelected := self.selections.any (!·.isNegated), globToSelection, set }

/-- The names `name` stands for: every defined type for `all`. -/
private def names (self : TypesBuilder) (name : String) : List String :=
  if name == "all" then self.types.keys else [name]

/-- `select` (`all` selects every defined type). -/
def select (self : TypesBuilder) (name : String) : TypesBuilder :=
  { self with selections := self.selections ++ (self.names name).map (Selection.select · ()) }

/-- `negate` (`all` negates every defined type). -/
def negate (self : TypesBuilder) (name : String) : TypesBuilder :=
  { self with selections := self.selections ++ (self.names name).map (Selection.negate · ()) }

/-- `clear`: remove the type's definitions. -/
def clear (self : TypesBuilder) (name : String) : TypesBuilder :=
  { self with types := self.types.erase name }

/-- `add`: one more glob for the type `name`, which must be letters and numbers only and not
`all`. -/
def add (self : TypesBuilder) (name glob : String) : Except Error TypesBuilder :=
  if name == "all" || !name.all RegexSyntax.Ast.Parse.isAlphanumeric then
    throw .invalidDefinition
  else
    let d := (self.types.get? name).getD { name, globs := #[] }
    return { self with types := self.types.insert name { d with globs := d.globs.push glob } }

/-- `add_def`: `name:glob`, or `name:include:a,b,...` for the globs of types already defined. -/
def addDef (self : TypesBuilder) («def» : String) : Except Error TypesBuilder :=
  match «def».splitOn ":" with
  | [name, glob] =>
    if name.isEmpty || glob.isEmpty then throw .invalidDefinition else self.add name glob
  | [name, kw, typesString] => do
    if name.isEmpty || kw != "include" || typesString.isEmpty then throw .invalidDefinition
    let types := typesString.splitOn ","
    -- Check every type first, so a failure changes nothing.
    if types.any (!self.types.contains ·) then throw .invalidDefinition
    types.foldlM (init := self) fun b typeName =>
      (b.types.get? typeName |>.map (·.globs) |>.getD #[]).foldlM (·.add name ·) b
  | _ => throw .invalidDefinition

/-- `add_defaults`: the definitions of `default_types.rs`. -/
def addDefaults (self : TypesBuilder) : TypesBuilder :=
  DefaultTypes.DEFAULT_TYPES.foldl (init := self) fun b (names, exts) =>
    names.foldl (init := b) fun b name =>
      exts.foldl (init := b) fun b ext =>
        match b.add name ext with
        | .ok b => b
        | .error _ => panic! "adding a default type should never fail" -- unreachable: every default name is alphanumeric

end TypesBuilder

end Leangrep.Ignore

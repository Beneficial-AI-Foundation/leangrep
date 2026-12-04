import CODE.Leangrep.Ignore.Gitignore

/-!
Port of `ripgrep/crates/ignore/src/overrides.rs` (PLAN.md P8.2): `Override` and
`OverrideBuilder`, a gitignore matcher with whitelist and ignore swapped. `Override.Glob` is in
`Ignore/Api.lean` (P1.7).

Deliberate differences from Rust:
- `case_insensitive` returns the builder, not a `Result` (Rust's own TODO says it should).
-/
namespace Leangrep.Ignore

/-- `Override`: the user's override globs. -/
structure Override where
  gi : Gitignore
  deriving Inhabited

/-- `OverrideBuilder`. -/
structure OverrideBuilder where
  builder : GitignoreBuilder

namespace Override

/-- `Override::empty`: never matches. -/
def empty : Override := ⟨.empty⟩

/-- `path`: the directory matches are relative to. -/
def path (self : Override) : String := self.gi.path

def isEmpty (self : Override) : Bool := self.gi.isEmpty

/-- `num_ignores`: the globs starting with `!` (whitelists of the inner gitignore). -/
def numIgnores (self : Override) : Nat := self.gi.numWhitelists

/-- `num_whitelists`. -/
def numWhitelists (self : Override) : Nat := self.gi.numIgnores

/-- `matched`: gitignore's answer inverted; with a whitelist glob, an unmatched file is
ignored. -/
def matched (self : Override) (path : String) (isDir : Bool) : Match Override.Glob :=
  if self.isEmpty then .none
  else
    let mat := (self.gi.matched path isDir).invert
    if mat.isNone && self.numWhitelists > 0 && !isDir then .ignore .unmatchedIgnore
    else mat.map .matched

end Override

namespace OverrideBuilder

/-- `OverrideBuilder::new`: globs match relative to `path`; unclosed classes are errors. -/
def new (path : String) : OverrideBuilder := ⟨(GitignoreBuilder.new path).allowUnclosedClass false⟩

def build (self : OverrideBuilder) : Except Error Override := return ⟨← self.builder.build⟩

/-- `add`: one glob in gitignore syntax, `!` meaning "ignore". -/
def add (self : OverrideBuilder) (glob : String) : Except Error OverrideBuilder :=
  return ⟨← self.builder.addLine none glob⟩

/-- `case_insensitive`, for the globs added after it. -/
def caseInsensitive (self : OverrideBuilder) (yes : Bool) : OverrideBuilder :=
  ⟨self.builder.caseInsensitive yes⟩

/-- `allow_unclosed_class` (default false). -/
def allowUnclosedClass (self : OverrideBuilder) (yes : Bool) : OverrideBuilder :=
  ⟨self.builder.allowUnclosedClass yes⟩

end OverrideBuilder

end Leangrep.Ignore

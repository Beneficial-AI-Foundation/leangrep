import Leangrep.Core.Flags.LowArgs

/-!
Port of `ripgrep/crates/core/flags/mod.rs`: what a flag is.

Deliberate differences from the Rust:

- Rust's `trait Flag`, implemented by one unit struct per flag, is a `structure Flag` here,
  and each flag in `Defs.lean` is a value of it. Defaulted trait methods are defaulted fields.
- `doc_long` is not ported: rg's long help text is not printed (D-015). `completion_type` is
  not ported: `--generate` is skip-tier, so nothing generates completions.
- `update` returns the new `LowArgs` (Rust's `&mut LowArgs`), and its error is a `String`
  (Rust's `anyhow::Error`; D-015 compares no error text).
- The re-exports and submodule declarations of `mod.rs` are Lean imports.
-/
namespace Leangrep.Core.Flags

inductive Category where
  | input | search | filter | output | outputModes | logging | otherBehaviors
  deriving Repr, BEq, Inhabited

def Category.asStr : Category → String
  | .input => "input"
  | .search => "search"
  | .filter => "filter"
  | .output => "output"
  | .outputModes => "output-modes"
  | .logging => "logging"
  | .otherBehaviors => "other-behaviors"

/-- What the parser hands a flag's `update`: `switch false` only for a negated name. -/
inductive FlagValue where
  | switch (yes : Bool)
  | value (v : String)
  deriving Repr, BEq, Inhabited

def FlagValue.unwrapSwitch : FlagValue → Bool
  | .switch yes => yes
  | .value _ => panic! "got flag value but expected switch" -- unreachable: the parser gives switches only to switch flags

def FlagValue.unwrapValue : FlagValue → String
  | .switch _ => panic! "got switch but expected flag value" -- unreachable: the parser gives values only to non-switch flags
  | .value v => v

/-- One logical flag: its long name, optional short name, negation and aliases. -/
structure Flag where
  isSwitch : Bool
  /-- An ASCII character (Rust `u8`). -/
  nameShort : Option Char := none
  nameLong : String
  aliases : Array String := #[]
  nameNegated : Option String := none
  docVariable : Option String := none
  docCategory : Category
  docShort : String
  docChoices : Array String := #[]
  /-- Not in Rust: `false` for a later- or skip-tier flag (SCOPE.md), which the parser
  recognises and `checkSupported` rejects. -/
  supported : Bool := true
  update : FlagValue → LowArgs → Except String LowArgs

instance : Inhabited Flag :=
  ⟨{ isSwitch := true, nameLong := "", docCategory := .input, docShort := "",
     update := fun _ a => .ok a }⟩

end Leangrep.Core.Flags

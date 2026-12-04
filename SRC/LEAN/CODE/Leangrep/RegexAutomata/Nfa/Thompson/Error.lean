import CODE.Leangrep.RegexSyntax.Error
import CODE.Leangrep.RegexAutomata.Util.Primitives
import CODE.Leangrep.RegexAutomata.Util.Captures

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/error.rs`: `BuildError`, the error of building
a Thompson NFA.

Names: Rust re-exports it as `nfa::thompson::BuildError`, so it lives in the namespace
`Leangrep.RegexAutomata.Nfa.Thompson`.

Deliberate differences from Rust:
- No `Word` kind: the Unicode word tables are always present, so `UnicodeWordBoundaryError` is
  not ported (`Util/Look.lean`).
- `source` is not ported; `kind` is public, so callers match on it.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson

/-- Why building an NFA failed. -/
inductive BuildErrorKind where
  | «syntax» (err : RegexSyntax.Error)
  | captures (err : Util.Captures.GroupInfoError)
  | tooManyPatterns («given» limit : Nat)
  | tooManyStates («given» limit : Nat)
  | exceededSizeLimit (limit : Nat)
  | invalidCaptureIndex (index : UInt32)
  | unsupportedCaptures
  deriving BEq, Repr, Inhabited

/-- An error from building an NFA. -/
structure BuildError where
  kind : BuildErrorKind
  deriving BEq, Repr, Inhabited

namespace BuildError

/-- The size limit that was exceeded, if that is the error. -/
def sizeLimit (self : BuildError) : Option Nat :=
  match self.kind with
  | .exceededSizeLimit limit => some limit
  | _ => none

def «syntax» (err : RegexSyntax.Error) : BuildError := ⟨.«syntax» err⟩
def captures (err : Util.Captures.GroupInfoError) : BuildError := ⟨.captures err⟩
def tooManyPatterns («given» : Nat) : BuildError := ⟨.tooManyPatterns «given» PatternID.LIMIT⟩
def tooManyStates («given» : Nat) : BuildError := ⟨.tooManyStates «given» StateID.LIMIT⟩
def exceededSizeLimit (limit : Nat) : BuildError := ⟨.exceededSizeLimit limit⟩
def invalidCaptureIndex (index : UInt32) : BuildError := ⟨.invalidCaptureIndex index⟩
def unsupportedCaptures : BuildError := ⟨.unsupportedCaptures⟩

/-- Rust's `Display for BuildError`. -/
def toString (self : BuildError) : String :=
  match self.kind with
  | .«syntax» _ => "error parsing regex"
  | .captures _ => "error with capture groups"
  | .tooManyPatterns n limit =>
    s!"attempted to compile {n} patterns, which exceeds the limit of {limit}"
  | .tooManyStates n limit =>
    s!"attempted to compile {n} NFA states, which exceeds the limit of {limit}"
  | .exceededSizeLimit limit => s!"heap usage during NFA compilation exceeded limit of {limit}"
  | .invalidCaptureIndex index =>
    s!"capture group index {index} is invalid (too big or discontinuous)"
  | .unsupportedCaptures => "currently captures must be disabled when compiling a reverse NFA"

instance : ToString BuildError := ⟨toString⟩

end BuildError

end Leangrep.RegexAutomata.Nfa.Thompson

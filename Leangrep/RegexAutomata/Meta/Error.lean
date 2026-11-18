import Leangrep.RegexSyntax.Error
import Leangrep.RegexAutomata.Nfa.Thompson.Error

/-!
Port of `regex-automata-0.4.15/src/meta/error.rs`: `BuildError`, the error of building a
`meta::Regex`.

Deliberate differences from Rust: `ast` and `hir` are one constructor function, `syntax`,
since `RegexSyntax.Error` already holds either. `RetryError`, `RetryQuadraticError` and
`RetryFailError` are not ported: only the DFA and backtracker paths (D-006) raise them. `kind`
is public; `source` is not ported.
-/
namespace Leangrep.RegexAutomata.Meta

inductive BuildErrorKind where
  | «syntax» (pid : PatternID) (err : RegexSyntax.Error)
  | nfa (err : Nfa.Thompson.BuildError)
  deriving BEq, Repr, Inhabited

structure BuildError where
  kind : BuildErrorKind
  deriving BEq, Repr, Inhabited

namespace BuildError

/-- The pattern whose syntax was wrong, if that is the error. -/
def pattern (self : BuildError) : Option PatternID :=
  match self.kind with
  | .syntax pid _ => some pid
  | _ => none

/-- The size limit that was exceeded, if that is the error. -/
def sizeLimit (self : BuildError) : Option Nat :=
  match self.kind with
  | .nfa err => err.sizeLimit
  | _ => none

def syntaxError (self : BuildError) : Option RegexSyntax.Error :=
  match self.kind with
  | .syntax _ err => some err
  | _ => none

def «syntax» (pid : PatternID) (err : RegexSyntax.Error) : BuildError := ⟨.syntax pid err⟩
def nfa (err : Nfa.Thompson.BuildError) : BuildError := ⟨.nfa err⟩

/-- Rust's `Display for BuildError`. -/
def toString (self : BuildError) : String :=
  match self.kind with
  | .syntax pid _ => s!"error parsing pattern {pid.asUsize}"
  | .nfa _ => "error building NFA"

instance : ToString BuildError := ⟨toString⟩

end BuildError

end Leangrep.RegexAutomata.Meta

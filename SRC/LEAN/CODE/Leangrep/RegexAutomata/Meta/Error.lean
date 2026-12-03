import CODE.Leangrep.RegexSyntax.Error
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Error
import CODE.Leangrep.RegexAutomata.Util.Search

/-!
Port of `regex-automata-0.4.15/src/meta/error.rs`: `BuildError`, the error of building a
`meta::Regex`.

Deliberate differences from Rust: `ast` and `hir` are one constructor function, `syntax`,
since `RegexSyntax.Error` already holds either. `RetryError` and
`RetryQuadraticError` are not ported (see below). `kind`
is public; `source` is not ported.

`RetryFailError` (P17.5): what a lazy DFA search that quit or gave up reports to `Core`, which
then runs the engine that cannot fail. `From<MatchError>` is `RetryFailError.ofMatchError`.
Not ported: `RetryError` and `RetryQuadraticError`, which only `ReverseSuffix` and
`ReverseInner` raise (D-006).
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

/-- An error that makes `Core` retry a search with an engine that cannot fail: the lazy DFA
quit or gave up. Rust's carries the offset (`RetryFailError::from_offset`). -/
structure RetryFailError where
  offset : Nat
  deriving BEq, Repr, Inhabited

namespace RetryFailError

def fromOffset (offset : Nat) : RetryFailError := ⟨offset⟩

/-- `From<MatchError> for RetryFailError`: a quit or a give-up. The other two kinds cannot
occur in `meta` (Rust's version is the `unreachable` macro too). -/
def ofMatchError (merr : MatchError) : RetryFailError :=
  match merr.kind with
  | .quit _ offset => fromOffset offset
  | .gaveUp offset => fromOffset offset
  | .haystackTooLong _ | .unsupportedAnchored _ =>
    panic! s!"found impossible error in meta engine: {merr}" -- unreachable: `meta` avoids both by construction

/-- Rust's `Display`. -/
def toString (self : RetryFailError) : String := s!"regex engine failed at offset {self.offset}"

instance : ToString RetryFailError := ⟨toString⟩

end RetryFailError

end Leangrep.RegexAutomata.Meta

import CODE.Leangrep.RegexSyntax.Error
import CODE.Leangrep.RegexAutomata.Meta.Error
import CODE.Leangrep.Bstr.Escape

/-!
Port of `ripgrep/crates/regex/src/error.rs`: the error of building a grep-regex matcher.

Deliberate differences from Rust: `generic` takes the message (Rust takes any
`std::error::Error` and calls `to_string`). Syntax errors print as `RegexSyntax.Error` does,
without Rust's caret lines; stderr text is not compared with rg (D-015). `NotAllowed` and the
byte errors quote with Lean's `repr` and bstr's escaping, close to Rust's `{:?}`.
-/
namespace Leangrep.GrepRegex

/-- `ErrorKind` -/
inductive ErrorKind where
  /-- A syntax error, or a compiled regex that is too big: the underlying error's message. -/
  | regex (msg : String)
  /-- The pattern has a literal line terminator, which a match may not contain. -/
  | notAllowed (lit : String)
  /-- A line terminator that is not ASCII. -/
  | invalidLineTerminator (byte : UInt8)
  /-- The pattern must match a banned byte. -/
  | banned (byte : UInt8)
  deriving BEq, Repr, Inhabited

/-- `Error` -/
structure Error where
  kind : ErrorKind
  deriving BEq, Repr, Inhabited

namespace Error

def new (kind : ErrorKind) : Error := ⟨kind⟩

/-- `Error::generic`: an error carrying another error's message. -/
def generic (msg : String) : Error := ⟨.regex msg⟩

/-- `Error::regex`: from a `meta` build error. -/
def regex (err : RegexAutomata.Meta.BuildError) : Error :=
  match err.sizeLimit with
  | some limit => ⟨.regex s!"compiled regex exceeds size limit of {limit}"⟩
  | none => generic err.toString

private def quoteByte (b : UInt8) : String := "\"" ++ Bstr.Escape.escapeBytes (.mk #[b]) ++ "\""

def toString (self : Error) : String :=
  match self.kind with
  | .regex s => s
  | .notAllowed lit => s!"the literal {repr lit} is not allowed in a regex"
  | .invalidLineTerminator b => s!"line terminators must be ASCII, but {quoteByte b} is not"
  | .banned b => s!"pattern contains {quoteByte b} but it is impossible to match"

instance : ToString Error := ⟨toString⟩

end Error

end Leangrep.GrepRegex

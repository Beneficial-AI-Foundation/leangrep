import CODE.Leangrep.RegexSyntax.Ast
import CODE.Leangrep.RegexSyntax.Hir

/-!
Port of `regex-syntax-0.8.11/src/error.rs`: the error of the combined parser (`Parser` in
`parser.rs`), which is either an AST error or an HIR error.

Deliberate difference from Rust: `toString` gives `regex parse error: <kind message>`. Rust's
`Formatter` also prints the pattern with `^^^` under the error span. Stderr text is not
compared with rg (DECISIONS.md D-015).
-/
namespace Leangrep.RegexSyntax

/-- An error from parsing a pattern into an HIR. -/
inductive Error where
  /-- From concrete syntax to AST. -/
  | parse (err : Ast.Error)
  /-- From AST to HIR. -/
  | translate (err : Hir.Error)
  deriving BEq, Repr, Inhabited

-- ponytail: kind message only; port `Formatter` (caret lines) if rg's exact text is wanted.
def Error.toString : Error → String
  | .parse err => s!"regex parse error: {err.kind}"
  | .translate err => s!"regex parse error: {err.kind}"

instance : ToString Error := ⟨Error.toString⟩

end Leangrep.RegexSyntax

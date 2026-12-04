import CODE.Leangrep.RegexSyntax.Error
import CODE.Leangrep.RegexSyntax.Ast.Parse
import CODE.Leangrep.RegexSyntax.Hir.Translate

/-!
Port of `regex-syntax-0.8.11/src/parser.rs`: pattern to HIR in one step (parse, then
translate).

Deliberate difference from Rust: `ParserBuilder` and `Parser` are one structure holding the
two configurations, as the other builders are their `Config` (`Api.lean`). Each step builds
its state per call, so there is nothing else for a built `Parser` to hold, and its setters are
the fields of `ast` and `hir`.
-/
namespace Leangrep.RegexSyntax

/-- `ParserBuilder` and `Parser`: the options of the AST parser and of the translator. -/
structure Parser where
  ast : ParserConfig := {}
  hir : TranslatorConfig := {}
  deriving BEq, Repr, Inhabited

/-- `Parser::parse`: the HIR of `pattern`. -/
def Parser.parse (self : Parser) (pattern : String) : Except Error Hir := do
  let ast ← (Ast.parse self.ast pattern).mapError .parse
  (self.hir.build.translate pattern ast).mapError .translate

/-- `parse`: `Parser::parse` with the default options. -/
def parse (pattern : String) : Except Error Hir :=
  ({} : Parser).parse pattern

end Leangrep.RegexSyntax

import CODE.Leangrep.RegexSyntax.Ast
import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.Error

/-!
The contract of the regex-syntax port (PLAN.md Phase 1): the configuration structures with
Rust's builder defaults, and `Api`, whose fields are the functions the crate must provide.
Task P2.12 defines `RegexSyntax.api : Api` from the real functions.
-/
namespace Leangrep.RegexSyntax

/-- The options of `ast::parse::ParserBuilder`, with its defaults. -/
structure ParserConfig where
  /-- The `x` flag from the start. -/
  ignoreWhitespace : Bool := false
  /-- Maximum nesting depth of groups and classes. -/
  nestLimit : UInt32 := 250
  /-- Accept octal escapes such as `\141` (otherwise they are back-reference errors). -/
  octal : Bool := false
  /-- Accept `{,n}` as `{0,n}`. -/
  emptyMinRange : Bool := false
  deriving BEq, Repr, Inhabited

/-- The options of `hir::translate::TranslatorBuilder`, with its defaults. The flag fields
are the builder's setters: the starting value of each flag, which the pattern can change with
`(?i)` and the like. -/
structure TranslatorConfig where
  /-- Reject patterns that can match invalid UTF-8 (empty matches excepted). -/
  utf8 : Bool := true
  /-- The byte `.` excludes and `(?m:^)`/`(?m:$)` treat as the end of a line. -/
  lineTerminator : UInt8 := '\n'.toUInt8
  /-- `i` -/
  caseInsensitive : Bool := false
  /-- `m` -/
  multiLine : Bool := false
  /-- `s` -/
  dotMatchesNewLine : Bool := false
  /-- `R` -/
  crlf : Bool := false
  /-- `U` -/
  swapGreed : Bool := false
  /-- `u` -/
  unicode : Bool := true
  deriving BEq, Repr, Inhabited

/-- The functions the regex-syntax port provides. -/
structure Api where
  /-- `ast::parse::Parser::parse`: pattern to AST. -/
  parseAst : ParserConfig → String → Except Ast.Error Ast
  /-- `hir::translate::Translator::translate`: AST to HIR. The string is the pattern the AST
  was parsed from, used in errors. -/
  translate : TranslatorConfig → String → Ast → Except Hir.Error Hir
  /-- `Parser::parse` of `parser.rs`: both steps (Rust's top-level `ParserBuilder` sets the
  options of both). -/
  parse : ParserConfig → TranslatorConfig → String → Except Error Hir
  /-- `escape`: backslash every meta character. -/
  escape : String → String
  /-- `is_meta_character` -/
  isMetaCharacter : Char → Bool
  /-- `is_word_byte`: `[0-9A-Za-z_]` -/
  isWordByte : UInt8 → Bool

end Leangrep.RegexSyntax

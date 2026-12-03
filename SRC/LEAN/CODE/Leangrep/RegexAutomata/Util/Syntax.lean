import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.RegexAutomata.Api

/-!
Port of `regex-automata-0.4.15/src/util/syntax.rs`: parsing patterns with a `syntax::Config`.

Deliberate differences from Rust:
- `Config` is `SyntaxConfig` in `RegexAutomata/Api.lean` (P1.4), whose fields are public, so
  its setters and getters are not ported.
- `apply`, `apply_ast` and `apply_hir` return the updated options (Rust: `&mut` builders).
  regex-syntax's `ParserBuilder` is `RegexSyntax.Parser` (`Parser.lean`).
-/
namespace Leangrep.RegexAutomata

namespace SyntaxConfig

def new : SyntaxConfig := {}

/-- The AST parser's options. -/
def applyAst (self : SyntaxConfig) (b : RegexSyntax.ParserConfig) : RegexSyntax.ParserConfig :=
  { b with ignoreWhitespace := self.ignoreWhitespace, nestLimit := self.nestLimit,
           octal := self.octal }

/-- The translator's options. -/
def applyHir (self : SyntaxConfig) (b : RegexSyntax.TranslatorConfig) :
    RegexSyntax.TranslatorConfig :=
  { b with unicode := self.unicode, caseInsensitive := self.caseInsensitive,
           multiLine := self.multiLine, crlf := self.crlf,
           dotMatchesNewLine := self.dotMatchesNewLine, lineTerminator := self.lineTerminator,
           swapGreed := self.swapGreed, utf8 := self.utf8 }

/-- Both steps' options. -/
def apply (self : SyntaxConfig) (b : RegexSyntax.Parser) : RegexSyntax.Parser :=
  { ast := self.applyAst b.ast, hir := self.applyHir b.hir }

end SyntaxConfig

namespace Util.Syntax

def parseWith (pattern : String) (config : SyntaxConfig) : Except RegexSyntax.Error RegexSyntax.Hir :=
  (config.apply {}).parse pattern

def parse (pattern : String) : Except RegexSyntax.Error RegexSyntax.Hir :=
  parseWith pattern {}

def parseManyWith (patterns : Array String) (config : SyntaxConfig) :
    Except RegexSyntax.Error (Array RegexSyntax.Hir) :=
  patterns.mapM (parseWith · config)

def parseMany (patterns : Array String) : Except RegexSyntax.Error (Array RegexSyntax.Hir) :=
  parseManyWith patterns {}

end Util.Syntax

end Leangrep.RegexAutomata

import CODE.Leangrep.GrepRegex.Config
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir

/-!
The hypothesis about the translator the specs of the matcher's build are stated with (A-88). It replaces
`TranslatesWF` (every pattern), which is false: see `TranslatesWFOn`.
-/
namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
/-- The translator's output for the pattern text `ConfiguredHIR.new` translates (the patterns joined as
`(?:p1)|(?:p2)|…`, each escaped with `-F`) is well formed, under any parser and translator settings: tested
(suite `regex-spec`), not proved. A hypothesis about these patterns only (A-88): it fails for a negated class whose
ranges meet at the surrogate gap, such as `[^\x{D7FF}\x{E000}]`, whose translation (as Rust's) is not canonical. -/
def TranslatesWFOn (config : Config) (patterns : Array String) : Prop :=
  let alts := patterns.map fun p => if config.fixedStrings then s!"(?:{RegexSyntax.escape p})" else s!"(?:{p})"
  let pattern := "|".intercalate alts.toList
  ∀ (pc : ParserConfig) (tc : TranslatorConfig) (ast : Ast) (h : Hir),
    Ast.parse pc pattern = .ok ast → tc.build.translate pattern ast = .ok h → h.WF

end Leangrep.GrepRegex

import CODE.Leangrep.GrepRegex.Api
import CODE.Leangrep.GrepRegex.Ast
import CODE.Leangrep.GrepRegex.Ban
import CODE.Leangrep.GrepRegex.Error
import CODE.Leangrep.GrepRegex.NonMatching
import CODE.Leangrep.GrepRegex.Strip
import CODE.Leangrep.RegexSyntax
import CODE.Leangrep.RegexAutomata.Meta.Regex

/-!
Port of `ripgrep/crates/regex/src/config.rs`: `ConfiguredHIR`.

Deliberate differences from Rust: `Config` and its `Default` are in `Api.lean` (P1.5). The
`log::debug!` call is dropped. `to_regex` sets the same `meta` options as Rust, most of which
the PikeVM-only facade ignores (D-006).
-/
namespace Leangrep.GrepRegex

open Leangrep.RegexSyntax
open Leangrep.Matcher (ByteSet LineTerminator)

/-- `has_line_terminator`: does the literal contain a byte of the line terminator? -/
def hasLineTerminator (lineterm : LineTerminator) (literal : String) : Bool :=
  if lineterm.isCrlf then literal.toUTF8.toList.any (fun b => b == '\r'.toUInt8 || b == '\n'.toUInt8)
  else literal.toUTF8.toList.contains lineterm.asByte

/-- A configuration plus the HIR it produced. -/
structure ConfiguredHIR where
  config : Config
  hir : Hir
  deriving Repr

instance : Inhabited ConfiguredHIR := ⟨{ config := {}, hir := Hir.empty }⟩

namespace Config

/-- `is_case_insensitive`: the effective case insensitivity, with smart case applied. -/
def isCaseInsensitive (self : Config) (analysis : AstAnalysis) : Bool :=
  if self.caseInsensitive then true
  else if !self.caseSmart then false
  else analysis.anyLiteral && !analysis.anyUppercase

/-- `is_fixed_strings`: can the HIR be built directly as an alternation of literals? -/
def isFixedStrings (self : Config) (patterns : Array String) : Bool := Id.run do
  if self.caseInsensitive || self.caseSmart then return false
  if self.fixedStrings then
    if let some lineterm := self.lineTerminator then
      if patterns.any (hasLineTerminator lineterm) then return false
    return true
  for p in patterns do
    if p.any isMetaCharacter then return false
    if let some lineterm := self.lineTerminator then
      if hasLineTerminator lineterm p then return false
  return true

end Config

namespace ConfiguredHIR

/-- `ConfiguredHIR::new`: one HIR for the alternation of the patterns. -/
def new (config : Config) (patterns : Array String) : Except Error ConfiguredHIR := do
  if config.isFixedStrings patterns then
    return { config, hir := Hir.alternation (patterns.map (Hir.literal ·.toUTF8)) }
  let alts := patterns.map fun p =>
    if config.fixedStrings then s!"(?:{escape p})" else s!"(?:{p})"
  let pattern := "|".intercalate alts.toList
  let ast ← (Ast.parse { nestLimit := config.nestLimit, octal := config.octal,
                         ignoreWhitespace := config.ignoreWhitespace } pattern).mapError
    fun e => Error.generic (toString (RegexSyntax.Error.parse e))
  let analysis := AstAnalysis.fromAst ast
  let translator : TranslatorConfig := {
    utf8 := false, caseInsensitive := config.isCaseInsensitive analysis,
    multiLine := config.multiLine, dotMatchesNewLine := config.dotMatchesNewLine,
    crlf := config.crlf, swapGreed := config.swapGreed, unicode := config.unicode }
  let hir ← (translator.build.translate pattern ast).mapError
    fun e => Error.generic (toString (RegexSyntax.Error.translate e))
  if let some byte := config.ban then Ban.check hir byte
  -- Not needed in the fixed-strings case: `isFixedStrings` is false if a pattern contains a
  -- line terminator.
  let hir ← match config.lineTerminator with
    | none => pure hir
    | some lineTerm => stripFromMatch hir lineTerm
  return { config, hir }

/-- `to_regex`: the `meta` regex of this HIR. -/
def toRegex (self : ConfiguredHIR) : Except Error RegexAutomata.Meta.Regex :=
  let metaConfig : RegexAutomata.Config := {
    utf8Empty := false, nfaSizeLimit := some self.config.sizeLimit,
    onepassSizeLimit := some (10 * (1 <<< 20)), dfaSizeLimit := some (1 * (1 <<< 20)),
    dfaStateLimit := some 1000, hybridCacheCapacity := self.config.dfaSizeLimit }
  (RegexAutomata.Meta.Regex.builder.configure metaConfig |>.buildFromHir self.hir).mapError Error.regex

/-- `non_matching_bytes` -/
def nonMatchingBytes (self : ConfiguredHIR) : ByteSet := GrepRegex.nonMatchingBytes self.hir

/-- `line_terminator`: none when the HIR has a haystack anchor (`\A`, `\z`), which disables
the searcher's fast line path (ripgrep issue 2260). -/
def lineTerminator (self : ConfiguredHIR) : Option LineTerminator :=
  if self.hir.properties.lookSet.containsAnchorHaystack then none
  else self.config.lineTerminator

/-- `line_anchor_start` -/
def lineAnchorStart (self : ConfiguredHIR) : Hir.Look :=
  if self.config.crlf then .startCRLF else .startLF

/-- `line_anchor_end` -/
def lineAnchorEnd (self : ConfiguredHIR) : Hir.Look :=
  if self.config.crlf then .endCRLF else .endLF

/-- `into_whole_line`: must match from the start to the end of a line. -/
def intoWholeLine (self : ConfiguredHIR) : ConfiguredHIR :=
  { self with hir := Hir.concat #[Hir.look self.lineAnchorStart, self.hir,
                                  Hir.look self.lineAnchorEnd] }

/-- `into_word`: must match at word boundaries (half boundaries, as in Rust). -/
def intoWord (self : ConfiguredHIR) : ConfiguredHIR :=
  let u := self.config.unicode
  { self with hir := Hir.concat #[
      Hir.look (if u then .wordStartHalfUnicode else .wordStartHalfAscii), self.hir,
      Hir.look (if u then .wordEndHalfUnicode else .wordEndHalfAscii)] }

end ConfiguredHIR

/-- `Config::build_many` -/
def Config.buildMany (self : Config) (patterns : Array String) : Except Error ConfiguredHIR :=
  ConfiguredHIR.new self patterns

end Leangrep.GrepRegex

import CODE.Leangrep.RegexSyntax.Ast.Parse
import CODE.Leangrep.RegexSyntax.UnicodeTables

/-!
Port of `ripgrep/crates/regex/src/ast.rs`: `AstAnalysis`, which smart case uses.

Deliberate differences from Rust: the analysis is a value threaded through the walk instead of
`&mut self`. Rust's `char::is_uppercase` is the Unicode `Uppercase` property; here it is read
from regex-syntax's `property_bool` table (both Unicode 16).
-/
namespace Leangrep.GrepRegex

open Leangrep.RegexSyntax

/-- `AstAnalysis` -/
structure AstAnalysis where
  /-- A literal uppercase character occurs in the regex. -/
  anyUppercase : Bool := false
  /-- The regex contains a literal. -/
  anyLiteral : Bool := false
  deriving BEq, Repr, Inhabited

namespace AstAnalysis

private def uppercaseTable : Thunk UnicodeTables.Ranges :=
  ⟨fun _ => (UnicodeTables.byName UnicodeTables.propertyBool.get "Uppercase").getD #[]⟩

/-- Rust's `char::is_uppercase`. -/
def isUppercase (c : Char) : Bool :=
  if c.val < 0x80 then 'A' ≤ c && c ≤ 'Z' else UnicodeTables.contains uppercaseTable.get c

def new : AstAnalysis := {}

/-- `done`: nothing more can change. -/
def done (self : AstAnalysis) : Bool := self.anyUppercase && self.anyLiteral

def fromAstLiteral (self : AstAnalysis) (ast : Ast.Literal) : AstAnalysis :=
  { anyLiteral := true, anyUppercase := self.anyUppercase || isUppercase ast.c }

mutual
def fromAstImpl (self : AstAnalysis) (ast : Ast) : AstAnalysis :=
  if self.done then self else
  match ast with
  | .empty _ | .flags _ | .dot _ | .assertion _ | .classUnicode _ | .classPerl _ => self
  | .literal x => self.fromAstLiteral x
  | .classBracketed ⟨_, _, kind⟩ => self.fromAstClassSet kind
  | .repetition ⟨_, _, _, ast⟩ => self.fromAstImpl ast
  | .group ⟨_, _, ast⟩ => self.fromAstImpl ast
  | .alternation ⟨_, asts⟩ => asts.foldl fromAstImpl self
  | .concat ⟨_, asts⟩ => asts.foldl fromAstImpl self

def fromAstClassSet (self : AstAnalysis) (ast : Ast.ClassSet) : AstAnalysis :=
  if self.done then self else
  match ast with
  | .item item => self.fromAstClassSetItem item
  | .binaryOp ⟨_, _, lhs, rhs⟩ => (self.fromAstClassSet lhs).fromAstClassSet rhs

def fromAstClassSetItem (self : AstAnalysis) (ast : Ast.ClassSetItem) : AstAnalysis :=
  if self.done then self else
  match ast with
  | .empty _ | .ascii _ | .unicode _ | .perl _ => self
  | .literal x => self.fromAstLiteral x
  | .range x => (self.fromAstLiteral x.start).fromAstLiteral x.end
  | .bracketed ⟨_, _, kind⟩ => self.fromAstClassSet kind
  | .union ⟨_, items⟩ => items.foldl fromAstClassSetItem self
end

/-- `AstAnalysis::from_ast` -/
def fromAst (ast : Ast) : AstAnalysis := new.fromAstImpl ast

/-- `AstAnalysis::from_pattern` (test-only in Rust): `none` if the pattern does not parse. -/
def fromPattern (pattern : String) : Option AstAnalysis :=
  match Ast.parse {} pattern with
  | .ok ast => some (fromAst ast)
  | .error _ => none

end AstAnalysis

end Leangrep.GrepRegex

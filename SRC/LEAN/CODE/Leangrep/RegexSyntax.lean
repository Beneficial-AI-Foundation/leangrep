import CODE.Leangrep.RegexSyntax.Parser

/-!
Port of `regex-syntax-0.8.11/src/lib.rs`, the crate root: `escape`, `escape_into`, and
`api`, the crate's contract (`Api.lean`) built from the real functions.

Deliberate differences from Rust: `is_meta_character` and `is_escapeable_character` are in
`Ast/Parse.lean`, which uses them; `is_word_byte` and `is_word_character` are in
`Unicode.lean` (`Unicode.isWordCharacter`). `try_is_word_character` cannot fail here, so it
is not ported. `escape_into` returns the extended buffer instead of appending in place.
-/
namespace Leangrep.RegexSyntax

/-- `escape_into`: `buf` followed by `text` with every meta character backslashed. -/
def escapeInto (text : String) (buf : String) : String :=
  text.foldl (fun buf c => (if isMetaCharacter c then buf.push '\\' else buf).push c) buf

/-- `escape`: `text` with every meta character backslashed, so it matches literally. -/
def escape (text : String) : String :=
  escapeInto text ""

/-- The regex-syntax contract. -/
def api : Api where
  parseAst := Ast.parse
  translate config := config.build.translate
  parse ast hir := Parser.parse { ast, hir }
  escape := escape
  isMetaCharacter := isMetaCharacter
  isWordByte := isWordByte

end Leangrep.RegexSyntax

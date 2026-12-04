import CODE.Leangrep.Bstr.Escape

/-!
Port of `ripgrep/crates/cli/src/escape.rs`: `escape` and `unescape`, which call bstr's
`escape_bytes` and `unescape_bytes` (`Leangrep/Bstr/Escape.lean`).

Deliberate difference from the Rust: `escape_os` and `unescape_os` are not ported. Arguments
and paths are `String` (D-008), so they would be `escape` and `unescape` again.
-/
namespace Leangrep.Cli

/-- Escape arbitrary bytes into a human readable string. The dual of `unescape`. -/
def escape (bytes : ByteArray) : String := Bstr.Escape.escapeBytes bytes

/-- Unescape `\t`, `\r`, `\n`, `\0` and `\xZZ`; everything else is left as is. The dual of
`escape`. -/
def unescape (s : String) : ByteArray := Bstr.Escape.unescapeBytes s

end Leangrep.Cli

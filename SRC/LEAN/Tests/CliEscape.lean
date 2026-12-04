import CODE.Leangrep.Cli.Escape
import Tests.Harness

/-!
Suite `cli-escape` (PLAN.md P11.4a): the tests of `ripgrep/crates/cli/src/escape.rs`, with
Rust's names. A test with several assertions has one check per assertion, numbered.
-/
namespace Tests.CliEscape
open Tests
open Leangrep.Cli (escape unescape)

def b (s : String) : List UInt8 := s.toUTF8.toList

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `assert_eq!(b(expected), unescape(input))` -/
def un (name : String) (expected : List UInt8) (input : String) : TestM Unit :=
  checkEq name (unescape input).toList expected

def run : TestM Unit := do
  un "empty 1" [] ""
  checkEq "empty 2" (escape ByteArray.empty) ""
  un "backslash 1" (b "\\") r"\\"
  checkEq "backslash 2" (escape (bytes (b "\\"))) r"\\"
  un "nul 1" [0] r"\x00"
  un "nul 2" [0] r"\0"
  checkEq "nul 3" (escape (bytes [0])) r"\0"
  un "nl 1" (b "\n") r"\n"
  checkEq "nl 2" (escape (bytes (b "\n"))) r"\n"
  un "tab 1" (b "\t") r"\t"
  checkEq "tab 2" (escape (bytes (b "\t"))) r"\t"
  un "carriage 1" (b "\r") r"\r"
  checkEq "carriage 2" (escape (bytes (b "\r"))) r"\r"
  un "nothing_simple 1" (b "\\a") r"\a"
  un "nothing_simple 2" (b "\\a") r"\\a"
  checkEq "nothing_simple 3" (escape (bytes (b "\\a"))) r"\\a"
  un "nothing_hex0 1" (b "\\x") r"\x"
  un "nothing_hex0 2" (b "\\x") r"\\x"
  checkEq "nothing_hex0 3" (escape (bytes (b "\\x"))) r"\\x"
  un "nothing_hex1 1" (b "\\xz") r"\xz"
  un "nothing_hex1 2" (b "\\xz") r"\\xz"
  checkEq "nothing_hex1 3" (escape (bytes (b "\\xz"))) r"\\xz"
  un "nothing_hex2 1" (b "\\xzz") r"\xzz"
  un "nothing_hex2 2" (b "\\xzz") r"\\xzz"
  checkEq "nothing_hex2 3" (escape (bytes (b "\\xzz"))) r"\\xzz"
  checkEq "invalid_utf8 1" (escape (bytes [0xFF])) r"\xFF"
  checkEq "invalid_utf8 2" (escape (bytes [0x61, 0xFF, 0x62])) r"a\xFFb"

end Tests.CliEscape

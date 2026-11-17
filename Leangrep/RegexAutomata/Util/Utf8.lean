/-!
Port of `regex-automata-0.4.15/src/util/utf8.rs`. So far only `is_boundary` (P1.4, for
`Input.isCharBoundary`); the decoding functions come with task P3.3.
-/
namespace Leangrep.RegexAutomata.Util.Utf8

/-- Does offset `i` start a UTF-8 encoded scalar value, or is it the end of `bytes`? -/
def isBoundary (bytes : ByteArray) (i : Nat) : Bool :=
  if h : i < bytes.size then
    let b := bytes[i]
    -- ASCII, or a byte with the two high bits set (a leading byte).
    b ≤ 0b0111_1111 || b ≥ 0b1100_0000
  else i == bytes.size

end Leangrep.RegexAutomata.Util.Utf8

import CODE.Leangrep.Bstr.Utf8

/-!
Port of `bstr-1.13.0/src/escape_bytes.rs`: `escapeBytes` (Rust `ByteSlice::escape_bytes`,
the `EscapeBytes` iterator collected into a string) and `unescapeBytes` (Rust
`ByteVec::unescape_bytes`, the `UnescapeBytes` iterator collected into bytes).

Deliberate difference from Rust: both are written as loops that produce the whole result,
instead of character-at-a-time state machines; the states map onto the match arms.
-/
namespace Leangrep.Bstr.Escape

/-- An uppercase hexadecimal digit (Rust `hexdigit_to_char`), for `d < 16`. -/
private def hexdigitToChar (d : UInt8) : Char :=
  if d < 10 then Char.ofUInt8 (0x30 + d) else Char.ofUInt8 (0x37 + d)

/-- Escape arbitrary bytes into a printable string. Valid non-ASCII UTF-8 passes through;
printable ASCII other than space and `\` passes through; `\0 \n \r \t \\` get their usual
escapes; every other byte becomes `\xNN`. -/
def escapeBytes (bs : ByteArray) : String := Id.run do
  let mut out := ""
  let mut i := 0
  for _ in [0:bs.size] do
    if bs.size ≤ i then break
    -- Valid non-ASCII UTF-8 is passed through. Invalid UTF-8 and ASCII peel one byte off.
    match Utf8.decode bs i with
    | (some ch, size) =>
      if size != 1 then
        out := out.push ch
        i := i + size
        continue
    | (none, _) => pure ()
    let b := bs[i]!
    i := i + 1
    out :=
      if (0x21 ≤ b && b ≤ 0x5B) || (0x5D ≤ b && b ≤ 0x7E) then out.push (Char.ofUInt8 b)
      else match b with
        | 0x00 => out ++ "\\0"
        | 0x0A => out ++ "\\n"
        | 0x0D => out ++ "\\r"
        | 0x09 => out ++ "\\t"
        | 0x5C => out ++ "\\\\"
        | _ => (out ++ "\\x").push (hexdigitToChar (b >>> 4)) |>.push (hexdigitToChar (b &&& 0xF))
  return out

/-- The value of a hexadecimal digit (Rust `char_to_hexdigit`), or `none`. -/
private def charToHexdigit (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toUInt8 - 0x30)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toUInt8 - 0x37)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toUInt8 - 0x57)
  else none

/-- Append the UTF-8 encoding of each character. -/
private def pushChars (out : ByteArray) (cs : List Char) : ByteArray :=
  cs.foldl (fun out c => out ++ c.toString.toUTF8) out

/-- Undo `escapeBytes`: `\0 \\ \r \n \t` and `\xNN` (either case) become bytes. An invalid
or incomplete escape sequence unescapes as itself. -/
def unescapeBytes (s : String) : ByteArray :=
  go s.toList .empty
where
  go : List Char → ByteArray → ByteArray
    | [], out => out
    | '\\' :: rest, out =>
      match rest with
      | [] => out.push 0x5C
      | '0' :: r => go r (out.push 0x00)
      | '\\' :: r => go r (out.push 0x5C)
      | 'r' :: r => go r (out.push 0x0D)
      | 'n' :: r => go r (out.push 0x0A)
      | 't' :: r => go r (out.push 0x09)
      | 'x' :: r =>
        match r with
        | [] => pushChars out ['\\', 'x']
        | c1 :: r =>
          match charToHexdigit c1 with
          | none => go r (pushChars out ['\\', 'x', c1])
          | some hi =>
            match r with
            | [] => pushChars out ['\\', 'x', c1]
            | c2 :: r =>
              match charToHexdigit c2 with
              | some lo => go r (out.push ((hi <<< 4) ||| lo))
              | none => go r (pushChars out ['\\', 'x', c1, c2])
      | c :: r => go r (pushChars out ['\\', c])
    | c :: rest, out => go rest (pushChars out [c])

end Leangrep.Bstr.Escape

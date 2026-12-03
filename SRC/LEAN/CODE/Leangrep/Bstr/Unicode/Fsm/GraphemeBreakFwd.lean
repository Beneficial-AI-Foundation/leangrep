import CODE.Leangrep.RegexAutomata.Dfa.Sparse

/-!
Port of `bstr-1.13.0/src/unicode/fsm/grapheme_break_fwd.rs`: the sparse DFA that finds the
end of the grapheme cluster at the start of a haystack (anchored, forward).

Deliberate differences from Rust:
- The little-endian file is embedded as hex text with `include_str` (Lean has no
  `include_bytes`; DECISIONS.md D-007), written by `scripts/gen-bstr-fsm.py`. The big-endian
  file is not embedded: the port runs on little-endian Linux only (D-014, D-024).
- Rust's `Lazy` and `expect` become a `Thunk` of the read's result; `decodeGrapheme` stops on
  an error as Rust's `expect` does. The suite `bstr-grapheme` reads the DFA, so a broken file
  fails there first.
-/
namespace Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd
open Leangrep.RegexAutomata.Dfa.Sparse (DFA)
open Leangrep.RegexAutomata.Util.Wire (DeserializeError)

-- Written by `scripts/gen-bstr-fsm.py` so that `lake build` sees a changed file (it does not
-- track `include_str` files).
-- hex sha256: 2afc25955e418c854515f33cf32ac7f2831b00996edd12ccc12c9c1ae627bfba

/-- Hex text to bytes. Characters that are not hex digits (the line breaks) are skipped. -/
def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  let mut out := ByteArray.emptyWithCapacity (s.length / 2)
  let mut hi : Option Nat := none
  for c in s.toList do
    let some d := digit c | continue
    match hi with
    | none => hi := some d
    | some h => out := out.push (h * 16 + d).toUInt8; hi := none
  return out

/-- `GRAPHEME_BREAK_FWD`: the DFA of `grapheme_break_fwd.littleendian.dfa`, decoded, read and
validated at first use. -/
def GRAPHEME_BREAK_FWD : Thunk (Except DeserializeError DFA) :=
  ⟨fun _ => (DFA.fromBytes (unhex (include_str "grapheme_break_fwd.littleendian.hex"))).map (·.1)⟩

end Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd

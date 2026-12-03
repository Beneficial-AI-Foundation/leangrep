import CODE.Leangrep.Bstr.Utf8
import CODE.Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd
import CODE.Leangrep.RegexAutomata.Dfa.Search

/-!
Port of `bstr-1.13.0/src/unicode/grapheme.rs`, forward half: `decode_grapheme` and the
`GraphemeIndices` iterator's `next` (with `ext_slice.rs`'s `grapheme_indices`).

Deliberate differences from Rust:
- `decodeGrapheme` takes the whole `ByteArray` and an offset instead of a sub-slice, and
  returns only the size: Rust's `&str` is a borrow, here it would be a copy, and ripgrep reads
  only the offsets (`crates/printer/src/standard.rs:1300`). The DFA search runs over the span
  `start..size`, so the end of input is the end of the array, as for the sub-slice. The byte
  before `start` is the search's look-behind, which a sub-slice does not have; it cannot
  change a result, because every anchored start state of the DFA is the same state (the suite
  `bstr-grapheme` checks this).
- `graphemeIndices` returns the `(start, end)` pairs as an array, as the port's other
  iterators do, without the `&str`.
- Not ported: `decode_last_grapheme`, `Graphemes`, the reverse iterator, the reverse and
  regional-indicator DFAs, words and sentences. ripgrep uses only `grapheme_indices`.
-/
namespace Leangrep.Bstr.Unicode.Grapheme
open Leangrep.RegexAutomata
open Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd (GRAPHEME_BREAK_FWD)

/-- Rust's `u8::is_ascii_whitespace`: space, tab, LF, form feed, CR (not vertical tab). -/
@[inline] private def isAsciiWhitespace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0C || b == 0x0D

/-- `decode_grapheme` on `bs[start..]`: the byte length of the grapheme cluster that starts
there, 0 when `start` is at the end. On invalid UTF-8 it is the length of the invalid
sequence, which Rust yields as U+FFFD. -/
def decodeGrapheme (bs : ByteArray) (start : Nat := 0) : Nat :=
  if bs.size ≤ start then 0
  else if bs.size - start ≥ 2
      && bs[start]! < 0x80 && bs[start + 1]! < 0x80
      && !isAsciiWhitespace bs[start]! then
    1
  else match GRAPHEME_BREAK_FWD.get with
  | .error e => panic! s!"serialized DFA should be valid: {e}" -- unreachable: bstr's file, read by suite bstr-grapheme
  | .ok dfa =>
    let input := ((Input.new bs).setRange start bs.size).setAnchored .yes
    match Dfa.Automaton.trySearchFwd dfa input with
    | .ok (some hm) => hm.offset - start
    | .ok none => (Utf8.decodeLossy bs start).2
    | .error e => panic! s!"{e}" -- unreachable: anchored search, and the DFA has no quit byte

/-- A cluster is found only before the end: what makes `graphemeIndices` end. -/
private theorem lt_size_of_decodeGrapheme_ne_zero {bs : ByteArray} {i : Nat}
    (h : decodeGrapheme bs i ≠ 0) : i < bs.size := by
  unfold decodeGrapheme at h
  split at h
  · contradiction
  · omega

/-- `grapheme_indices`: the start and end offset of every grapheme cluster of `bs`, in
order. -/
def graphemeIndices (bs : ByteArray) : Array (Nat × Nat) :=
  go 0 #[]
where
  go (i : Nat) (out : Array (Nat × Nat)) : Array (Nat × Nat) :=
    let size := decodeGrapheme bs i
    if _h : size == 0 then out else go (i + size) (out.push (i, i + size))
  termination_by bs.size - i
  decreasing_by
    have hne : decodeGrapheme bs i ≠ 0 := by simpa [size] using _h
    have := lt_size_of_decodeGrapheme_ne_zero hne
    omega

end Leangrep.Bstr.Unicode.Grapheme

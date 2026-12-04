import CODE.Leangrep.Printer.Util
import PROOF.LeangrepProofs.Basic

/-!
# Proofs about `Leangrep/Printer/Util.lean` (PLAN.md P18.2d)

`trimLineTerminator` asks whether `buf[line]` ends with the searcher's line terminator. It used
to ask `LineTerminator.isSuffix` of a copy of those bytes; it now asks `isSuffixRange`, which reads
the one byte in place. `isSuffixRange_eq` says the two tests are the same, and
`trimLineTerminator_eq` that the function is the one it was, written out with the old test.

Main theorems: `isSuffixRange_eq`, `trimLineTerminator_eq`.
-/
namespace Leangrep.Printer

open Leangrep.Matcher (Match LineTerminator)

/-- Reading the last byte of `buf[start..stop]` in place is `isSuffix` of the copy: `extract`
clamps the end to the buffer, and its last byte is the buffer's byte before that end. -/
theorem isSuffixRange_eq (lineTerm : LineTerminator) (buf : ByteArray) (start stop : Nat) :
    isSuffixRange lineTerm buf start stop = lineTerm.isSuffix (buf.extract start stop) := by
  unfold isSuffixRange LineTerminator.isSuffix
  have hsz : (buf.extract start stop).size = min stop buf.size - start := ByteArray.size_extract
  by_cases h : start < min stop buf.size
  · have hpos : (buf.extract start stop).size > 0 := by omega
    have hidx : (buf.extract start stop).size - 1 < (buf.extract start stop).size := by omega
    have hb : min stop buf.size - 1 < buf.size := by omega
    have hlast : (buf.extract start stop)[(buf.extract start stop).size - 1]! =
        buf[min stop buf.size - 1]! := by
      rw [getElem!_pos (buf.extract start stop) _ hidx, getElem!_pos buf _ hb,
        ByteArray.getElem_extract hidx]
      congr 1
      omega
    simp only [h, hpos, hlast]
  · have h0 : ¬ (buf.extract start stop).size > 0 := by omega
    simp only [h, h0, decide_false, Bool.false_and]

/-- info: 'Leangrep.Printer.isSuffixRange_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isSuffixRange_eq

/-- `trimLineTerminator` is the function it was before P18.2d: its body with the test written as
`isSuffix` of the copied bytes. -/
theorem trimLineTerminator_eq (searcher : Searcher) (buf : ByteArray) (line : Match) :
    trimLineTerminator searcher buf line =
      (if searcher.lineTerminator.isSuffix (buf.extract line.start line.end) then
        let e := line.end - 1
        let e := if searcher.lineTerminator.isCrlf && e > 0 && buf[e - 1]? == some '\r'.toUInt8
          then e - 1 else e
        (buf.extract e line.end, line.withEnd e)
      else (.empty, line)) := by
  unfold trimLineTerminator
  simp only [isSuffixRange_eq]

/-- info: 'Leangrep.Printer.trimLineTerminator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trimLineTerminator_eq

end Leangrep.Printer

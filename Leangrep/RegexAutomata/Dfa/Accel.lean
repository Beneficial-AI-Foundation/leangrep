import Leangrep.Memchr

/-!
Port of `regex-automata-0.4.15/src/dfa/accel.rs:93-127`: the two searches an accelerated
state runs, for one to three needle bytes, over `Leangrep/Memchr.lean`.

Deliberate differences from Rust: only `find_fwd` and `find_rev` so far. The accelerator
tables of the dense DFA (`Accels`, `Accel`) come with P16.2.
-/
namespace Leangrep.RegexAutomata.Dfa.Accel
open Leangrep.Memchr

/-- `find_fwd`: the first offset at or after `at` holding one of the needles. -/
def findFwd (needles haystack : ByteArray) («at» : Nat) : Option Nat :=
  match needles.size with
  | 1 => memchr needles[0]! haystack «at»
  | 2 => memchr2 needles[0]! needles[1]! haystack «at»
  | 3 => memchr3 needles[0]! needles[1]! needles[2]! haystack «at»
  | n => panic! s!"invalid needles length: {n}" -- unreachable: an accelerator holds 1 to 3 bytes (`try_state` checks)

/-- `find_rev`: the last offset before `at` holding one of the needles. -/
def findRev (needles haystack : ByteArray) («at» : Nat) : Option Nat :=
  match needles.size with
  | 1 => memrchr needles[0]! haystack 0 «at»
  | 2 => memrchr2 needles[0]! needles[1]! haystack 0 «at»
  | 3 => memrchr3 needles[0]! needles[1]! needles[2]! haystack 0 «at»
  | n => panic! s!"invalid needles length: {n}" -- unreachable: an accelerator holds 1 to 3 bytes (`try_state` checks)

end Leangrep.RegexAutomata.Dfa.Accel

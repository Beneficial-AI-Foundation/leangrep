import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.GrepRegex.Error

/-!
Port of `ripgrep/crates/regex/src/ban.rs`: reject an HIR with a sub-expression that must match
a banned byte.
-/
namespace Leangrep.GrepRegex.Ban

open Leangrep.RegexSyntax

/-- `check`: an error when a sub-expression of `expr` must match `byte`. -/
def check (expr : Hir) (byte : UInt8) : Except Error Unit := do
  if byte ≥ 0x80 then
    panic! "ban byte must be ASCII" -- unreachable: Rust asserts it; ripgrep bans only NUL
  let ch := Char.ofNat byte.toNat
  let invalid : Except Error Unit := throw (.new (.banned byte))
  match expr with
  | ⟨.empty, _⟩ | ⟨.look _, _⟩ => pure ()
  | ⟨.literal lit, _⟩ => if lit.bytes.toList.contains byte then invalid
  | ⟨.class (.unicode cls), _⟩ =>
    if (cls.ranges.map (·.len)).sum == 1 && cls.ranges.any (fun r => r.start ≤ ch && ch ≤ r.end)
    then invalid
  | ⟨.class (.bytes cls), _⟩ =>
    if (cls.ranges.map (·.len)).sum == 1 && cls.ranges.any (fun r => r.start ≤ byte && byte ≤ r.end)
    then invalid
  | ⟨.repetition ⟨_, _, _, sub⟩, _⟩ => check sub byte
  | ⟨.capture ⟨_, _, sub⟩, _⟩ => check sub byte
  | ⟨.concat xs, _⟩ | ⟨.alternation xs, _⟩ => xs.attach.forM fun ⟨x, _⟩ => check x byte

end Leangrep.GrepRegex.Ban

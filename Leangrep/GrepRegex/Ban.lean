import Leangrep.RegexSyntax.Hir
import Leangrep.GrepRegex.Error

/-!
Port of `ripgrep/crates/regex/src/ban.rs`: reject an HIR with a sub-expression that must match
a banned byte.
-/
namespace Leangrep.GrepRegex.Ban

open Leangrep.RegexSyntax

/-- `check`: an error when a sub-expression of `expr` must match `byte`. -/
partial def check (expr : Hir) (byte : UInt8) : Except Error Unit := do
  if byte ≥ 0x80 then
    panic! "ban byte must be ASCII" -- unreachable: Rust asserts it; ripgrep bans only NUL
  let ch := Char.ofNat byte.toNat
  let invalid : Except Error Unit := throw (.new (.banned byte))
  match expr.kind with
  | .empty | .look _ => pure ()
  | .literal lit => if lit.bytes.toList.contains byte then invalid
  | .class (.unicode cls) =>
    if (cls.ranges.map (·.len)).sum == 1 && cls.ranges.any (fun r => r.start ≤ ch && ch ≤ r.end)
    then invalid
  | .class (.bytes cls) =>
    if (cls.ranges.map (·.len)).sum == 1 && cls.ranges.any (fun r => r.start ≤ byte && byte ≤ r.end)
    then invalid
  | .repetition x => check x.sub byte
  | .capture x => check x.sub byte
  | .concat xs | .alternation xs => xs.forM (check · byte)

end Leangrep.GrepRegex.Ban

import Std.Tactic.BVDecide

/-!
# Facts about masks and shifts of `UInt8` and `UInt32` (PLAN.md P13.16, P13.21)

The one module of `LeangrepProofs` that may use `bv_decide` (DECISIONS.md A-25, the user's answer to
Q-24; `scripts/lint.sh` rejects the word in every other proof file). The lemmas say nothing about the
port: they are what the UTF-8 proofs need of `x &&& m`, `x &&& ~~~m` and `x ||| m` for the masks
`m = 2^k - 1` of `Utf8Sequences.splitContinuation`. `bv_decide` gives each lemma an axiom of its own
(`..._native.bv_decide.ax_...`, named after the lemma), and a theorem that uses a lemma lists that axiom
in its guard. PLAN.md P13.21 proves every lemma here by hand and removes this module's `bv_decide`.

Lemmas: `or_mask_lt`.
-/
namespace Leangrep.Proofs.BitMask

/-- Two values whose high parts (all but the low six bits) differ, the smaller `x` first: setting
all six low bits of `x` still leaves it below `y`. -/
theorem or_mask_lt (x y : UInt32) (h : (x &&& ~~~0x3F) ≠ (y &&& ~~~0x3F)) (hxy : x ≤ y) :
    (x ||| 0x3F) < y := by
  bv_decide

/-- info: 'Leangrep.Proofs.BitMask.or_mask_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 or_mask_lt._native.bv_decide.ax_1_5] -/
#guard_msgs in
#print axioms or_mask_lt

end Leangrep.Proofs.BitMask

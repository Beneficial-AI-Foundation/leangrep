/-!
Port of `regex-syntax-0.8.11/src/hir/interval.rs`.

So far only the `IntervalSet` type (P1.3); the `Interval` and `Bound` traits and the set
operations come with task P2.6.
-/
namespace Leangrep.RegexSyntax.Hir

/-- A sorted set of non-overlapping, non-adjacent intervals. `folded` records that the set is
known to be case folded; it is only an optimisation, so equality ignores it, as in Rust. -/
structure IntervalSet (I : Type) where
  ranges : Array I
  folded : Bool
  deriving Repr, Inhabited

instance [BEq I] : BEq (IntervalSet I) := ⟨fun a b => a.ranges == b.ranges⟩

end Leangrep.RegexSyntax.Hir

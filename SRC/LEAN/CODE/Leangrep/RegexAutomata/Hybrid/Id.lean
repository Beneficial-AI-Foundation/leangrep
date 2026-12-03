/-!
Port of `regex-automata-0.4.15/src/hybrid/id.rs`: `LazyStateID`, the state ID of the lazy
DFA. It is the state's offset in the transition table (index times the stride) with five tag
bits on top, from bit 31 down: unknown, dead, quit, start, match. A search follows the table
while the ID is untagged (`isTagged` false) and leaves the fast path on a tagged one.
`LazyStateIDError` is `new`'s error.

Deliberate differences from Rust:
- Rust's `usize` arguments are `Nat`; the ID holds a `UInt32` as Rust's does, and
  `newUnchecked` truncates to 32 bits as Rust's `id as u32` does.
- `LazyStateIDError.attempted` is a `Nat` (Rust: `u64`).
- Only the 32- and 64-bit `MAX_BIT` (31) is ported, not the 16-bit one.
- The doc comment's example (`find_leftmost_first`, over `create_cache` and `next_state`) is
  ported with the searches in P17.3, where it can run.
-/
namespace Leangrep.RegexAutomata.Hybrid

/-- A value too large for a `LazyStateID`. -/
structure LazyStateIDError where
  attempted : Nat
  deriving BEq, Repr, Inhabited

/-- A lazy DFA state ID: an offset in the transition table, possibly tagged. -/
structure LazyStateID where
  val : UInt32
  deriving BEq, Ord, Hashable, Inhabited

/-- Rust's derived `Debug`: the raw value, tag bits included. -/
instance : Repr LazyStateID := ⟨fun s _ => s!"LazyStateID({s.val})"⟩

namespace LazyStateID

def MAX_BIT : Nat := 31
def MASK_UNKNOWN : Nat := 1 <<< MAX_BIT
def MASK_DEAD : Nat := 1 <<< (MAX_BIT - 1)
def MASK_QUIT : Nat := 1 <<< (MAX_BIT - 2)
def MASK_START : Nat := 1 <<< (MAX_BIT - 3)
def MASK_MATCH : Nat := 1 <<< (MAX_BIT - 4)
/-- The largest untagged ID, 2^27 - 1. -/
def MAX : Nat := MASK_MATCH - 1

/-- `new_unchecked`: no range check; a value above 32 bits wraps. -/
def newUnchecked (id : Nat) : LazyStateID := ⟨id.toUInt32⟩

/-- `new`: an error above `MAX`. -/
def new (id : Nat) : Except LazyStateIDError LazyStateID :=
  if id > MAX then .error ⟨id⟩ else .ok (newUnchecked id)

/-- `as_usize_unchecked`: the raw value, tag bits included. -/
@[inline]
def asUsizeUnchecked (self : LazyStateID) : Nat := self.val.toNat

/-- `as_usize_untagged`: the value without its tag bits. -/
@[inline]
def asUsizeUntagged (self : LazyStateID) : Nat := self.asUsizeUnchecked &&& MAX

def toUnknown (self : LazyStateID) : LazyStateID := newUnchecked (self.asUsizeUnchecked ||| MASK_UNKNOWN)
def toDead (self : LazyStateID) : LazyStateID := newUnchecked (self.asUsizeUnchecked ||| MASK_DEAD)
def toQuit (self : LazyStateID) : LazyStateID := newUnchecked (self.asUsizeUnchecked ||| MASK_QUIT)
def toStart (self : LazyStateID) : LazyStateID := newUnchecked (self.asUsizeUnchecked ||| MASK_START)
def toMatch (self : LazyStateID) : LazyStateID := newUnchecked (self.asUsizeUnchecked ||| MASK_MATCH)

/-- Whether any tag bit is set: unknown, dead, quit, start or match. -/
@[inline]
def isTagged (self : LazyStateID) : Bool := self.asUsizeUnchecked > MAX
@[inline]
def isUnknown (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_UNKNOWN > 0
@[inline]
def isDead (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_DEAD > 0
@[inline]
def isQuit (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_QUIT > 0
@[inline]
def isStart (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_START > 0
@[inline]
def isMatch (self : LazyStateID) : Bool := self.asUsizeUnchecked &&& MASK_MATCH > 0

end LazyStateID

/-- Rust's `Display` for `LazyStateIDError`. -/
def LazyStateIDError.toString (e : LazyStateIDError) : String :=
  s!"failed to create LazyStateID from {e.attempted}, which exceeds {LazyStateID.MAX}"

instance : ToString LazyStateIDError := ⟨LazyStateIDError.toString⟩

end Leangrep.RegexAutomata.Hybrid

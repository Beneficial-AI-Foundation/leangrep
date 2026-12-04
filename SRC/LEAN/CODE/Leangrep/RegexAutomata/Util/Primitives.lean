/-!
Port of `regex-automata-0.4.15/src/util/primitives.rs`: `SmallIndex` and the two identifier
types built on it, `PatternID` and `StateID`, with their errors.

Deliberate differences from Rust:
- The `index_type_impls!` macro is written out for `PatternID` and `StateID`.
- Associated constants keep their Rust names (`PatternID.MAX`, `LIMIT`, `ZERO`).
- Not ported: `NonMaxUsize` (capture slots are `Option Nat`), the byte encodings
  (`from_ne_bytes`, `to_ne_bytes`, used only by DFA serialisation), `as_u64`, `as_i32`, the
  `Index` impls (use `.asUsize`), and the crate-internal iterators.
-/
namespace Leangrep.RegexAutomata

/-- An index that fits in a `u32` and in an `i32`: at most `i32::MAX - 1`. -/
structure SmallIndex where
  val : UInt32
  deriving BEq, Ord, Hashable, Repr, Inhabited

/-- A value that does not fit in a `SmallIndex`. -/
structure SmallIndexError where
  attempted : Nat
  deriving BEq, Repr, Inhabited

namespace SmallIndex

/-- The largest index, `i32::MAX - 1`. -/
def MAX : SmallIndex := ⟨0x7FFF_FFFE⟩
/-- The number of representable indices. -/
def LIMIT : Nat := MAX.val.toNat + 1
def ZERO : SmallIndex := ⟨0⟩

def new (index : Nat) : Except SmallIndexError SmallIndex :=
  if index ≤ MAX.val.toNat then .ok ⟨index.toUInt32⟩ else .error ⟨index⟩

/-- No range check; an out-of-range value wraps to 32 bits. -/
def newUnchecked (index : Nat) : SmallIndex := ⟨index.toUInt32⟩

/-- Like `new`, for values the caller knows are in range. -/
def must (index : Nat) : SmallIndex :=
  match new index with
  | .ok i => i
  | .error _ => panic! "invalid small index" -- unreachable: callers pass values ≤ MAX

def asUsize (self : SmallIndex) : Nat := self.val.toNat
def asU32 (self : SmallIndex) : UInt32 := self.val
/-- One more than this index; always fits. -/
def oneMore (self : SmallIndex) : Nat := self.asUsize + 1

end SmallIndex

/-- The identifier of a pattern: its position among the patterns of a regex. -/
structure PatternID where
  idx : SmallIndex
  deriving BEq, Ord, Hashable, Inhabited

instance : Repr PatternID := ⟨fun p _ => s!"PatternID({p.idx.val})"⟩

/-- A value too large for a `PatternID`. -/
structure PatternIDError where
  attempted : Nat
  deriving BEq, Repr, Inhabited

namespace PatternID

def MAX : PatternID := ⟨SmallIndex.MAX⟩
def LIMIT : Nat := SmallIndex.LIMIT
def ZERO : PatternID := ⟨SmallIndex.ZERO⟩

def new (value : Nat) : Except PatternIDError PatternID :=
  match SmallIndex.new value with
  | .ok i => .ok ⟨i⟩
  | .error e => .error ⟨e.attempted⟩

def newUnchecked (value : Nat) : PatternID := ⟨SmallIndex.newUnchecked value⟩

/-- Like `new`, for values the caller knows are in range. -/
def must (value : Nat) : PatternID :=
  match new value with
  | .ok p => p
  | .error _ => panic! "invalid PatternID value" -- unreachable: callers pass values ≤ MAX

def asUsize (self : PatternID) : Nat := self.idx.asUsize
def asU32 (self : PatternID) : UInt32 := self.idx.asU32
def oneMore (self : PatternID) : Nat := self.idx.oneMore

end PatternID

def PatternIDError.toString (e : PatternIDError) : String :=
  s!"failed to create PatternID from {e.attempted}, which exceeds {repr PatternID.MAX}"

/-- The identifier of a state in a finite automaton. -/
structure StateID where
  idx : SmallIndex
  deriving BEq, Ord, Hashable, Inhabited

instance : Repr StateID := ⟨fun s _ => s!"StateID({s.idx.val})"⟩

/-- A value too large for a `StateID`. -/
structure StateIDError where
  attempted : Nat
  deriving BEq, Repr, Inhabited

namespace StateID

def MAX : StateID := ⟨SmallIndex.MAX⟩
def LIMIT : Nat := SmallIndex.LIMIT
def ZERO : StateID := ⟨SmallIndex.ZERO⟩

def new (value : Nat) : Except StateIDError StateID :=
  match SmallIndex.new value with
  | .ok i => .ok ⟨i⟩
  | .error e => .error ⟨e.attempted⟩

def newUnchecked (value : Nat) : StateID := ⟨SmallIndex.newUnchecked value⟩

/-- Like `new`, for values the caller knows are in range. -/
def must (value : Nat) : StateID :=
  match new value with
  | .ok s => s
  | .error _ => panic! "invalid StateID value" -- unreachable: callers pass values ≤ MAX

def asUsize (self : StateID) : Nat := self.idx.asUsize
def asU32 (self : StateID) : UInt32 := self.idx.asU32
def oneMore (self : StateID) : Nat := self.idx.oneMore

end StateID

def StateIDError.toString (e : StateIDError) : String :=
  s!"failed to create StateID from {e.attempted}, which exceeds {repr StateID.MAX}"

end Leangrep.RegexAutomata

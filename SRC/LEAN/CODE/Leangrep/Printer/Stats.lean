import CODE.Leangrep.Printer.Util

/-!
Port of `ripgrep/crates/printer/src/stats.rs`: `Stats`, the aggregate statistics a printer's
sink keeps for `--stats`, and `class MonadClock`, which Rust does not have (DECISIONS.md PR-4,
accepted as option A in A-15; D-005 "Clock").

Deliberate differences from Rust:
- `class MonadClock m` (`monoNanosNow`) is how pure code reads the time. Rust's sinks call
  `Instant::now()` in `begin` and `finish`; here the `Sink` instances of the printers ask
  `[MonadClock m]` and read it there. The instance for the real clock is in the printer's I/O module.
  The `Id` instance returns 0, so a sink run in `Id` (the printers' unit tests) records no
  time.
- `elapsed` is a `NiceDuration` of nanoseconds; the counts are `Nat` (D-021).
- Rust's four `Add` and `AddAssign` impls are one `Stats.add` with its `Add` instance, and its
  getters are the fields. `Serialize` waits for the JSON printer (P11.8b).
-/
namespace Leangrep.Printer

/-- A source of monotonic time in nanoseconds. -/
class MonadClock (m : Type → Type) where
  monoNanosNow : m Nat

/-- No time passes in `Id`. -/
instance : MonadClock Id := ⟨pure 0⟩

/-- Summary statistics produced at the end of a search. When statistics are reported by a
printer, they correspond to all searches executed with that printer's sink. -/
structure Stats where
  elapsed : NiceDuration := {}
  searches : Nat := 0
  searchesWithMatch : Nat := 0
  bytesSearched : Nat := 0
  bytesPrinted : Nat := 0
  /-- The lines that took part in a match; with multi-line matches, every line of every match. -/
  matchedLines : Nat := 0
  /-- The matches. There may be several on a line. -/
  «matches» : Nat := 0
  deriving BEq, Inhabited, Repr

namespace Stats

/-- `Stats::new`: every statistic is 0. -/
def new : Stats := {}

/-- `add_elapsed`, in nanoseconds. -/
def addElapsed (self : Stats) (nanos : Nat) : Stats :=
  { self with elapsed := ⟨self.elapsed.nanos + nanos⟩ }

def addSearches (self : Stats) (n : Nat) : Stats := { self with searches := self.searches + n }

def addSearchesWithMatch (self : Stats) (n : Nat) : Stats :=
  { self with searchesWithMatch := self.searchesWithMatch + n }

def addBytesSearched (self : Stats) (n : Nat) : Stats :=
  { self with bytesSearched := self.bytesSearched + n }

def addBytesPrinted (self : Stats) (n : Nat) : Stats :=
  { self with bytesPrinted := self.bytesPrinted + n }

def addMatchedLines (self : Stats) (n : Nat) : Stats :=
  { self with matchedLines := self.matchedLines + n }

def addMatches (self : Stats) (n : Nat) : Stats := { self with «matches» := self.«matches» + n }

/-- `Add` and `AddAssign`: every statistic summed. -/
def add (self rhs : Stats) : Stats where
  elapsed := ⟨self.elapsed.nanos + rhs.elapsed.nanos⟩
  searches := self.searches + rhs.searches
  searchesWithMatch := self.searchesWithMatch + rhs.searchesWithMatch
  bytesSearched := self.bytesSearched + rhs.bytesSearched
  bytesPrinted := self.bytesPrinted + rhs.bytesPrinted
  matchedLines := self.matchedLines + rhs.matchedLines
  «matches» := self.«matches» + rhs.«matches»

instance : Add Stats := ⟨add⟩

end Stats

end Leangrep.Printer

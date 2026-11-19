import Leangrep.Printer.Api

/-!
Port of `ripgrep/crates/printer/src/counter.rs`: `CounterWriter`, a writer that counts the
bytes written through it.

Deliberate difference from Rust: it wraps the printer's `Output` (D-005) instead of any
writer, so `write` cannot fail and has no `flush`; colour passes through with `Output` in
P11.2. `get_mut` and `into_inner` are the field `wtr`.
-/
namespace Leangrep.Printer

structure CounterWriter where
  wtr : Output
  /-- Bytes written since construction or the last `resetCount`. -/
  count : Nat := 0
  /-- Bytes written before the last `resetCount` (Rust's field `total_count`). -/
  priorCount : Nat := 0
  deriving Inhabited

namespace CounterWriter

def new (wtr : Output) : CounterWriter := { wtr }

/-- Bytes written since construction. -/
def totalCount (self : CounterWriter) : Nat := self.priorCount + self.count

/-- Start counting from 0 again; the total keeps the bytes counted so far. -/
def resetCount (self : CounterWriter) : CounterWriter :=
  { self with priorCount := self.priorCount + self.count, count := 0 }

def write (self : CounterWriter) (buf : ByteArray) : CounterWriter :=
  { self with wtr := { bytes := self.wtr.bytes ++ buf }, count := self.count + buf.size }

end CounterWriter

end Leangrep.Printer

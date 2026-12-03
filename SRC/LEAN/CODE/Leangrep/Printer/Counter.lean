import CODE.Leangrep.Printer.Api

/-!
Port of `ripgrep/crates/printer/src/counter.rs`: `CounterWriter`, a writer that counts the
bytes written through it.

Deliberate difference from Rust: it wraps the printer's `Output` (D-005) instead of any
writer, so `write` cannot fail and has no `flush`. `get_mut` and `into_inner` are the field
`wtr`. As in Rust, the bytes of a colour setting are not counted. `takeOutput` is Lean only:
it is how the I/O layer gets what a printer wrote (D-005).
-/
namespace Leangrep.Printer

open Leangrep.Termcolor (WriteColor)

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

@[inline]
def write (self : CounterWriter) (buf : ByteArray) : CounterWriter :=
  { self with wtr := WriteColor.write self.wtr buf, count := self.count + buf.size }

/-- The output written so far, leaving it empty; the counts are kept. -/
def takeOutput (self : CounterWriter) : ByteArray × CounterWriter :=
  (self.wtr.bytes, { self with wtr := { self.wtr with bytes := .empty } })

instance : WriteColor CounterWriter where
  write := write
  supportsColor self := WriteColor.supportsColor self.wtr
  setColor self spec := { self with wtr := WriteColor.setColor self.wtr spec }
  reset self := { self with wtr := WriteColor.reset self.wtr }

end CounterWriter

end Leangrep.Printer

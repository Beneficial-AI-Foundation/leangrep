import CODE.Leangrep.Searcher.Api
import CODE.Leangrep.Memchr

/-!
Port of `ripgrep/crates/searcher/src/line_buffer.rs`: the rolling buffer that the reader
strategy (P5.7) searches. `fill` reads through the `Reader` class (D-005) until the buffer
holds at least one complete line or the input ends, detecting binary data on the way, and
grows the buffer for long lines.

Deliberate differences from Rust:
- `BinaryDetection` is `Searcher.BinaryDetection` (one type for the searcher and the line
  buffer, see `Searcher/Searcher.lean`).
- `LineBufferBuilder` is `LineBuffer.Config` itself: set fields, then `build`.
- The buffer is a value. `LineBufferReader` owns the line buffer and the reader instead of
  borrowing them, and its methods return the new value. `fill` returns the new reader value
  together with its result, also on an error, because Rust's `fill` leaves the buffer changed
  when it fails (`buffer_limited_capacity1`).
- `fill`'s loop is a `repeat`: each read either ends the input or adds at least one byte, but
  how many reads that takes is unknown, so it has no fuel bound.
- `replaceBytes` works on a range `[start, stop)` of a buffer instead of a sub-slice.
- The `assert!`s of `consume` and `ensure_capacity` are not checked: they guard invariants the
  callers keep.
- `u64` offsets are `Nat` (D-021).
-/
namespace Leangrep.Searcher

open Leangrep.Memchr (memchr memrchr)

/-- The line buffer's default capacity, 64 KB. -/
def DEFAULT_BUFFER_CAPACITY : Nat := 64 * (1 <<< 10)

/-- How much memory beyond the buffer's capacity a long line (or a big context) may use. -/
inductive BufferAllocation where
  /-- Grow until the next line fits. The default. -/
  | eager
  /-- Grow by at most this many bytes in total, then fail. -/
  | error (limit : Nat)
  deriving BEq, Repr, Inhabited

/-- The error for an exceeded allocation limit. -/
def allocError (limit : Nat) : String :=
  s!"configured allocation limit ({limit}) exceeded"

namespace LineBuffer

/-- The line buffer's configuration, with Rust's defaults. Also `LineBufferBuilder`. -/
structure Config where
  capacity : Nat := DEFAULT_BUFFER_CAPACITY
  lineterm : UInt8 := '\n'.toUInt8
  bufferAlloc : BufferAllocation := .eager
  binary : BinaryDetection := .none
  deriving Repr, Inhabited

end LineBuffer

/-- A rolling buffer over a reader. `buf[pos:lastLineterm]` holds the complete lines not yet
consumed, `buf[lastLineterm:end]` a partial line read after them. -/
structure LineBuffer where
  config : LineBuffer.Config
  buf : ByteArray
  pos : Nat
  lastLineterm : Nat
  «end» : Nat
  absoluteByteOffset : Nat
  binaryByteOffset : Option Nat

/-- `LineBufferBuilder::build`. -/
def LineBuffer.Config.build (config : LineBuffer.Config) : LineBuffer :=
  { config, buf := ⟨Array.replicate config.capacity 0⟩, pos := 0, lastLineterm := 0, «end» := 0,
    absoluteByteOffset := 0, binaryByteOffset := none }

/-- `replace_bytes`'s loop from a found `src` at `i`: replace it and the run of `src` after it
byte by byte, then look for the next one with `memchr`. -/
private def replaceBytesFrom (bytes : ByteArray) (src replacement : UInt8) (i stop : Nat) :
    ByteArray :=
  let bytes := bytes.set! i replacement
  let rec run (bytes : ByteArray) (pos : Nat) : ByteArray × Nat :=
    if pos < stop && bytes[pos]! == src then run (bytes.set! pos replacement) (pos + 1)
    else (bytes, pos)
  termination_by stop - pos
  decreasing_by grind
  let (bytes, pos) := run bytes (i + 1)
  match memchr src bytes pos stop with
  | some j =>
    -- `memchr` answers in `[pos, stop)` and `pos > i`: the guard always holds.
    if i < j && j < stop then replaceBytesFrom bytes src replacement j stop else bytes
  | none => bytes
termination_by stop - i
decreasing_by grind

/-- Replace every `src` in `bytes[start:stop]` with `replacement`. Returns the new bytes and
the position of the first replacement relative to `start`, or `none` if there was none (and
always when `src == replacement`). -/
def replaceBytes (bytes : ByteArray) (src replacement : UInt8) (start : Nat := 0)
    (stop : Nat := bytes.size) : ByteArray × Option Nat :=
  if src == replacement then (bytes, none) else
  let stop := min stop bytes.size
  match memchr src bytes start stop with
  | none => (bytes, none)
  | some first => (replaceBytesFrom bytes src replacement first stop, some (first - start))

namespace LineBuffer

def setBinaryDetection (self : LineBuffer) (binary : BinaryDetection) : LineBuffer :=
  { self with config.binary := binary }

def clear (self : LineBuffer) : LineBuffer :=
  { self with pos := 0, lastLineterm := 0, «end» := 0, absoluteByteOffset := 0,
              binaryByteOffset := none }

-- ponytail: a copy of the unconsumed lines for every call, where Rust lends a slice; the
-- slice view of `Core.lean`'s marker (Phase 12).

/-- The complete lines not yet consumed. -/
def buffer (self : LineBuffer) : ByteArray := self.buf.extract self.pos self.lastLineterm

/-- The length of `buffer`. -/
def bufferLen (self : LineBuffer) : Nat := self.lastLineterm - self.pos

/-- The length of the free space after `end`. -/
def freeLen (self : LineBuffer) : Nat := self.buf.size - self.end

/-- Mark `amt` bytes at the start of `buffer` as consumed. -/
def consume (self : LineBuffer) (amt : Nat) : LineBuffer :=
  { self with pos := self.pos + amt, absoluteByteOffset := self.absoluteByteOffset + amt }

def consumeAll (self : LineBuffer) : LineBuffer := self.consume self.bufferLen

/-- Move the unconsumed bytes to the start of the buffer. -/
def roll (self : LineBuffer) : LineBuffer :=
  if self.pos == self.end then
    { self with pos := 0, lastLineterm := 0, «end» := 0 }
  else
    let rollLen := self.end - self.pos
    { self with buf := self.buf.copySlice self.pos self.buf 0 rollLen, pos := 0,
                lastLineterm := rollLen, «end» := rollLen }

/-- Grow the buffer if it has no free space. -/
def ensureCapacity (self : LineBuffer) : Except String LineBuffer := do
  if self.freeLen != 0 then return self
  -- The capacity may be 0, so the length used for the next size is at least 1.
  let len := max 1 self.buf.size
  let additional ← match self.config.bufferAlloc with
    | .eager => pure (len * 2)
    | .error limit =>
      let used := self.buf.size - self.config.capacity
      let n := min (len * 2) (limit - used)
      if n == 0 then throw (allocError (self.config.capacity + limit)) else pure n
  return { self with buf := self.buf ++ ⟨Array.replicate additional 0⟩ }

/-- Read until `buffer` holds at least one complete line, or the input ends. Returns whether
`buffer` is non-empty, the new line buffer and the new reader. -/
def fill {R : Type} {m : Type → Type} [Monad m] [Reader R m] (self : LineBuffer) (rdr : R) :
    m (Except String Bool × LineBuffer × R) := do
  -- After binary data under `quit`, read nothing more: the input ends once the buffer is
  -- consumed.
  if self.config.binary matches .quit _ && self.binaryByteOffset.isSome then
    return (.ok (self.bufferLen != 0), self, rdr)
  let mut self := self.roll
  let mut rdr := rdr
  repeat
    match self.ensureCapacity with
    | .error e => return (.error e, self, rdr)
    | .ok s => self := s
    let (bytes, rdr') ← match ← Reader.read rdr self.freeLen with
      | .error e => return (.error e, self, rdr)
      | .ok r => pure r
    rdr := rdr'
    let readlen := min bytes.size self.freeLen
    if readlen == 0 then
      -- Done reading for good only once the caller has consumed everything.
      self := { self with lastLineterm := self.end }
      return (.ok (self.bufferLen != 0), self, rdr)
    let oldend := self.end
    -- ponytail: each read arrives as a new `ByteArray` and is copied in; a `Reader` method
    -- that writes into the buffer's free space, as Rust's `read` does (Phase 12).
    self := { self with buf := bytes.copySlice 0 self.buf oldend readlen, «end» := oldend + readlen }
    -- Binary detection on the bytes just read.
    match self.config.binary with
    | .none => pure ()
    | .quit byte =>
      if let some i := memchr byte self.buf oldend self.end then
        self := { self with «end» := i, lastLineterm := i,
                            binaryByteOffset := some (self.absoluteByteOffset + i) }
        -- A binary byte first in the buffer leaves it empty.
        return (.ok (self.pos < self.end), self, rdr)
    | .convert byte =>
      let (buf, first) := replaceBytes self.buf byte self.config.lineterm oldend self.end
      self := { self with buf }
      if let some i := first then
        -- Record only the first binary offset.
        if self.binaryByteOffset.isNone then
          self := { self with binaryByteOffset := some (self.absoluteByteOffset + oldend + i) }
    if let some i := memrchr self.config.lineterm self.buf oldend self.end then
      self := { self with lastLineterm := i + 1 }
      return (.ok true, self, rdr)
    -- No line terminator yet, so no complete line: read more.
  return (.ok (self.bufferLen != 0), self, rdr) -- unreachable: `repeat` only ends by `return`

end LineBuffer

/-- A reader with a line buffer: the line buffer's interface to the search. -/
structure LineBufferReader (R : Type) where
  rdr : R
  lineBuffer : LineBuffer

namespace LineBufferReader

variable {R : Type}

def new (rdr : R) (lineBuffer : LineBuffer) : LineBufferReader R :=
  { rdr, lineBuffer := lineBuffer.clear }

def absoluteByteOffset (self : LineBufferReader R) : Nat := self.lineBuffer.absoluteByteOffset

def binaryByteOffset (self : LineBufferReader R) : Option Nat := self.lineBuffer.binaryByteOffset

def fill {m : Type → Type} [Monad m] [Reader R m] (self : LineBufferReader R) :
    m (Except String Bool × LineBufferReader R) := do
  let (r, lineBuffer, rdr) ← self.lineBuffer.fill self.rdr
  return (r, { rdr, lineBuffer })

def buffer (self : LineBufferReader R) : ByteArray := self.lineBuffer.buffer

def consume (self : LineBufferReader R) (amt : Nat) : LineBufferReader R :=
  { self with lineBuffer := self.lineBuffer.consume amt }

def consumeAll (self : LineBufferReader R) : LineBufferReader R :=
  { self with lineBuffer := self.lineBuffer.consumeAll }

end LineBufferReader

end Leangrep.Searcher

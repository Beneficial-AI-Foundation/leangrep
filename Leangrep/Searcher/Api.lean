import Leangrep.Searcher.Sink

/-!
The contract of the grep-searcher port (PLAN.md Phase 1): the reader abstraction and `Api`,
whose fields are the search entry points. Task P5.7 defines `Searcher.api : Api`.

`Config` with Rust's defaults, `BinaryDetection` and `Searcher` are in
`Searcher/Searcher.lean`, not here as PLAN.md first said: `Sink.lean` needs them, and this
module needs `Sink`.

A reader (DECISIONS.md D-005) is Rust's `io::Read`: a value threaded through the search like a
sink, with one action that reads at most `n` bytes in the searcher's monad. The I/O layer
of the searcher (P5.7) wraps a file handle; tests use an in-memory reader in a pure monad.

P17.6a (PR-12, A-22): `Matcher` has a fourth parameter, its cache type, so the two entry points
bind `Cache` beside `M Caps MErr`. Only the binder changed; taking and returning the cache is
P17.6b's accepted change to these signatures. Lean-specific (`Matcher.lean` header).
-/
namespace Leangrep.Searcher

/-- Rust's `io::Read` for a reader value of type `R` in the monad `m`. `read r n`, for
`n > 0`, returns at most `n` bytes and the reader's new value; no bytes means the end of the
input. An error is the I/O error's message, which the search returns as its `SinkError` (Rust:
`SinkError::error_io`). -/
class Reader (R : Type) (m : Type → Type) where
  read : R → Nat → m (Except String (ByteArray × R))

/-- The entry points of grep-searcher. A search returns the sink's final value, or the error
that stopped it; matcher errors become messages through `ToString`. -/
structure Api where
  /-- `SearcherBuilder::build`. -/
  build : Config → Searcher
  /-- `Searcher::search_slice`. -/
  searchSlice : {M Caps MErr Cache S : Type} → {m : Type → Type} → [Matcher M Caps MErr Cache] →
    [ToString MErr] → [Monad m] → [Sink S m] →
    Searcher → M → ByteArray → S → m (Except SinkError S)
  /-- `Searcher::search_reader`. -/
  searchReader : {M Caps MErr Cache R S : Type} → {m : Type → Type} → [Matcher M Caps MErr Cache] →
    [ToString MErr] → [Monad m] → [Reader R m] → [Sink S m] →
    Searcher → M → R → S → m (Except SinkError S)

end Leangrep.Searcher

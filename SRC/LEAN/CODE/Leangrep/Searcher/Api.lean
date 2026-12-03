import CODE.Leangrep.Searcher.Sink

/-!
The contract of the grep-searcher port (PLAN.md Phase 1): the reader abstraction and `Api`,
whose fields are the search entry points. Task P5.7 defines `Searcher.api : Api`.

`Config` with Rust's defaults, `BinaryDetection` and `Searcher` are in
`Searcher/Searcher.lean`, not here as PLAN.md first said: `Sink.lean` needs them, and this
module needs `Sink`.

A reader (DECISIONS.md D-005) is Rust's `io::Read`: a value threaded through the search like a
sink, with one action that reads at most `n` bytes in the searcher's monad. The I/O layer
of the searcher (P5.7) wraps a file handle; tests use an in-memory reader in a pure monad.

P17.6a and P17.6b (PR-12, A-22): `Matcher` has a fourth parameter, its cache type, so the two
entry points bind `Cache` beside `M Caps MErr`, take the matcher's cache after the matcher and
return it beside the sink. A search that fails returns no cache: the caller makes a new one with
`Matcher.newCache`. Lean-specific (`Matcher.lean` header).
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
  /-- `Searcher::search_slice`: the sink's final value and the matcher's cache. -/
  searchSlice : {M Caps MErr Cache S : Type} → {m : Type → Type} → [Matcher M Caps MErr Cache] →
    [ToString MErr] → [Monad m] → [Sink S m] →
    Searcher → M → Cache → ByteArray → S → m (Except SinkError (S × Cache))
  /-- `Searcher::search_reader`: the sink's final value and the matcher's cache. -/
  searchReader : {M Caps MErr Cache R S : Type} → {m : Type → Type} → [Matcher M Caps MErr Cache] →
    [ToString MErr] → [Monad m] → [Reader R m] → [Sink S m] →
    Searcher → M → Cache → R → S → m (Except SinkError (S × Cache))

end Leangrep.Searcher

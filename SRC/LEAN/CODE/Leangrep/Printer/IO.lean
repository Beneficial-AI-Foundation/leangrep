import CODE.Leangrep.Printer.Stats

/-!
The `IO` clock of the printers (DECISIONS.md PR-4, A-15). Rust's sinks call
`Instant::now()`; here the sinks read a `MonadClock` (`Printer/Stats.lean`), and in `IO` it is
`IO.monoNanosNow`, a monotonic clock like `Instant`'s.
-/
namespace Leangrep.Printer

instance : MonadClock IO := ⟨IO.monoNanosNow⟩

end Leangrep.Printer

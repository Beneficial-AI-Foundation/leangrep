import Leangrep.Printer.Util
import Leangrep.Printer.Api

/-!
Port of `ripgrep/crates/printer/src/path.rs`: `PathPrinterBuilder` and `PathPrinter`, which
print paths with a separator and a terminator (rg's `--files`).

Deliberate differences from Rust: no colour (P11.2) and no hyperlinks (skipped, SCOPE.md), so
`write` is the `supports_color() == false` branch. The builder is the `Config` structure.
-/
namespace Leangrep.Printer

/-- The options of `PathPrinterBuilder`, with Rust's defaults. -/
structure PathPrinterConfig where
  separator : Option UInt8 := none
  terminator : UInt8 := '\n'.toUInt8
  deriving BEq, Inhabited

structure PathPrinter where
  config : PathPrinterConfig
  wtr : Output
  deriving Inhabited

/-- `PathPrinterBuilder::build`. -/
def PathPrinterConfig.build (config : PathPrinterConfig) (wtr : Output) : PathPrinter :=
  { config, wtr }

/-- Write `path`, then the terminator. -/
def PathPrinter.write (self : PathPrinter) (path : String) : PathPrinter :=
  let ppath := (PrinterPath.new path).withSeparator self.config.separator
  { self with wtr := { bytes := (self.wtr.bytes ++ ppath.asBytes).push self.config.terminator } }

end Leangrep.Printer

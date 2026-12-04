import CODE.Leangrep.Printer.Util
import CODE.Leangrep.Printer.Api

/-!
Port of `ripgrep/crates/printer/src/path.rs`: `PathPrinterBuilder` and `PathPrinter`, which
print paths with a separator and a terminator (rg's `--files`).

Deliberate differences from Rust: no hyperlinks (skipped, SCOPE.md), so with colour `write`
only colours the path. The builder is the `Config` structure.
-/
namespace Leangrep.Printer

open Leangrep.Termcolor (WriteColor)

/-- The options of `PathPrinterBuilder`, with Rust's defaults. -/
structure PathPrinterConfig where
  colors : ColorSpecs := {}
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
  let wtr :=
    if !WriteColor.supportsColor self.wtr then WriteColor.write self.wtr ppath.asBytes
    else
      let wtr := WriteColor.setColor self.wtr self.config.colors.path
      WriteColor.reset (WriteColor.write wtr ppath.asBytes)
  { self with wtr := WriteColor.write wtr (ByteArray.mk #[self.config.terminator]) }

end Leangrep.Printer

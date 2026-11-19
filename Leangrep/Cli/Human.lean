/-!
Port of `ripgrep/crates/cli/src/human.rs`: `ParseSizeError` and `parseHumanReadableSize`.

Deliberate differences from the Rust:

- `Nat` has no bound, so `u64`'s are explicit: digits worth `2^64` or more are Rust's
  `InvalidInt` error (`ParseIntError` of kind `PosOverflow`, the only kind possible after
  the digit scan), a product of `2^64` or more is `Overflow`.
- `InvalidInt` holds the text of the `ParseIntError` it wraps, not the error.
- `From<ParseSizeError> for std::io::Error` is not ported: nothing here needs it.
-/
namespace Leangrep.Cli

inductive ParseSizeErrorKind where
  | invalidFormat
  | invalidInt (err : String)
  | overflow
  deriving BEq, Repr

/-- An error that occurs when parsing a human readable size description. -/
structure ParseSizeError where
  original : String
  kind : ParseSizeErrorKind
  deriving BEq, Repr

namespace ParseSizeError

def format (original : String) : ParseSizeError := { original, kind := .invalidFormat }

def int (original : String) (err : String) : ParseSizeError :=
  { original, kind := .invalidInt err }

def overflow (original : String) : ParseSizeError := { original, kind := .overflow }

instance : ToString ParseSizeError where
  toString e := match e.kind with
    | .invalidFormat =>
      s!"invalid format for size '{e.original}', which should be a non-empty sequence of \
        digits followed by an optional 'K', 'M' or 'G' suffix"
    | .invalidInt err => s!"invalid integer found in size '{e.original}': {err}"
    | .overflow => s!"size too big in '{e.original}'"

end ParseSizeError

/-- Parse a human readable size like `2M` into a corresponding number of bytes: `K`, `M` and
`G` multiply by `2^10`, `2^20` and `2^30`; no suffix means bytes. A size that does not fit
in a `u64` is an error. -/
def parseHumanReadableSize (size : String) : Except ParseSizeError Nat := do
  let cs := size.toList
  let digits := cs.takeWhile Char.isDigit
  if digits.isEmpty then throw (.format size)
  let value := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
  unless value < 2 ^ 64 do throw (.int size "number too large to fit in target type")
  let suffix := String.ofList (cs.drop digits.length)
  if suffix.isEmpty then return value
  let mult ← match suffix with
    | "K" => pure (2 ^ 10)
    | "M" => pure (2 ^ 20)
    | "G" => pure (2 ^ 30)
    | _ => throw (.format size)
  unless value * mult < 2 ^ 64 do throw (.overflow size)
  return value * mult

end Leangrep.Cli

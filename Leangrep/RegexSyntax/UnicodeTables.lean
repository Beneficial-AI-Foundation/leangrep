/-!
Port of the data in `regex-syntax-0.8.11/src/unicode_tables/` (Unicode 16.0.0), as embedded
text decoded in Lean (DECISIONS.md D-007).

`scripts/gen-unicode-tables.py` writes each Rust `&[(char, char)]` table to
`UnicodeTables/<file>_<const>.txt`, one range per line as two hex code points. So far only the
three tables the AST parser needs (P2.2); P2.7 adds the rest.

Deliberate difference: the tables are decoded when the module is initialised, not at first
use. Three small tables cost nothing; P2.7 decides how the full set is loaded.
-/
namespace Leangrep.RegexSyntax.UnicodeTables

-- Written by the generator so that `lake build` sees changed tables (it does not track
-- `include_str` files).
-- tables sha256: 6ebd4f37c05d78d5f52926e87b9db843d235546358a7ae7e2e420ca00fd5e0b4

/-- Decode a table file: one `START END` pair of hex code points per line. A malformed line
is a generator bug; it decodes as no range, and the entry-count checks of P2.7 catch it. -/
def decodeRanges (s : String) : Array (Char × Char) :=
  let hex (t : String) : Option Nat :=
    if t.isEmpty then none else t.foldl (init := some 0) fun acc c => do
      let n ← acc
      let d ← if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
      return n * 16 + d
  (s.splitOn "\n").foldl (init := #[]) fun out line =>
    match line.splitOn " " with
    | [a, b] => match hex a, hex b with
      | some a, some b => out.push (Char.ofNat a, Char.ofNat b)
      | _, _ => out
    | _ => out

/-- Whether `c` is in a sorted table of disjoint ranges (binary search). -/
def contains (table : Array (Char × Char)) (c : Char) : Bool := Id.run do
  let mut lo := 0
  let mut hi := table.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let (s, e) := table[mid]!
    if c < s then hi := mid
    else if e < c then lo := mid + 1
    else return true
  return false

/-- `property_bool::ALPHABETIC` -/
def alphabetic : Array (Char × Char) :=
  decodeRanges (include_str "UnicodeTables/property_bool_alphabetic.txt")

/-- `property_bool::WHITE_SPACE` -/
def whiteSpace : Array (Char × Char) :=
  decodeRanges (include_str "UnicodeTables/property_bool_white_space.txt")

/-- `general_category::NUMBER`: the categories `Nd`, `Nl` and `No`. -/
def number : Array (Char × Char) :=
  decodeRanges (include_str "UnicodeTables/general_category_number.txt")

end Leangrep.RegexSyntax.UnicodeTables

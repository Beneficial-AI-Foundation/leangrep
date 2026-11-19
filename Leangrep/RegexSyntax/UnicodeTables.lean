/-!
Port of the data in `regex-syntax-0.8.11/src/unicode_tables/` (Unicode 16.0.0), as embedded
text decoded in Lean (DECISIONS.md D-007).

`scripts/gen-unicode-tables.py` writes one text file per Rust module into `UnicodeTables/`
(formats in the script's header) and `UnicodeTables/manifest.txt`, the entry count of every
table, which suite `syntax-unicode` checks the decoded tables against.

Each module's file is decoded on first use: every table here is a `Thunk`, which the runtime
evaluates once, at the first `get`. Decoding them all when the module is initialised would
slow the start of every run.

Deliberate differences from Rust:
- A range module is one value, its `BY_NAME` list (sorted by name, as in Rust); single
  tables are looked up by name (`byName`), not through Rust's per-table constants.
- `perl_decimal` and `perl_space` are not converted: Rust compiles them only without the
  `unicode-gencat` and `unicode-bool` features, which are on by default, and
  `general_category` and `property_bool` hold the same tables.
-/
namespace Leangrep.RegexSyntax.UnicodeTables

-- Written by the generator so that `lake build` sees changed tables (it does not track
-- `include_str` files).
-- tables sha256: 9aee7be2ea66c67c29923b29ce10db861687644933949aac3f4a6e16f5fbd81e

/-- A table of closed scalar value ranges, sorted and disjoint. -/
abbrev Ranges := Array (Char × Char)

/-- The non-empty lines of a table file, each split at its spaces. -/
def rows (s : String) : Array (Array String) :=
  ((s.splitOn "\n").filter (!·.isEmpty)).toArray.map fun l => (l.splitOn " ").toArray

/-- The sections of a table file: a line `@NAME` starts the section NAME, which holds the rows
up to the next such line. -/
def sections (s : String) : Array (String × Array (Array String)) :=
  (rows s).foldl (init := #[]) fun out r =>
    match r with
    | #[n] => if n.startsWith "@" then out.push ((n.drop 1).toString, #[]) else out
    | _ => out.modify (out.size - 1) fun (n, rs) => (n, rs.push r)

/-- A hex number, its letters in either case (Rust's `from_str_radix(t, 16)` for a `t` of hex
digits; the AST parser's escapes use it too). The caller passes hex digits only: the
generator writes nothing else where a number goes, and a bad digit decodes wrongly, which the
manifest and table checks of `syntax-unicode` catch. -/
def hex (t : String) : Nat :=
  t.foldl (init := 0) fun n c =>
    n * 16 + if c.isDigit then c.toNat - '0'.toNat else (c.toNat ||| 0x20) - 'a'.toNat + 10

def char (t : String) : Char := Char.ofNat (hex t)

def toRanges (rs : Array (Array String)) : Ranges := rs.map fun r => (char r[0]!, char r[1]!)

/-- A range module: each table of its `BY_NAME`, by name, in name order. -/
def rangeModule (s : String) : Array (String × Ranges) :=
  (sections s).map fun (n, rs) => (n, toRanges rs)

/-- The value stored under `name` in a list sorted by name (Rust's `binary_search_by_key`). -/
def byName [Inhabited α] (tables : Array (String × α)) (name : String) : Option α :=
  (tables.binSearch (name, default) (·.1 < ·.1)).map (·.2)

/-- Whether `c` is in a sorted table of disjoint ranges (binary search). -/
def contains (table : Ranges) (c : Char) : Bool := Id.run do
  let mut lo := 0
  let mut hi := table.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let (s, e) := table[mid]!
    if c < s then hi := mid
    else if e < c then lo := mid + 1
    else return true
  return false

/-- `age::BY_NAME` -/
def age : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/age.txt")⟩

/-- `general_category::BY_NAME` -/
def generalCategory : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/general_category.txt")⟩

/-- `grapheme_cluster_break::BY_NAME` -/
def graphemeClusterBreak : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/grapheme_cluster_break.txt")⟩

/-- `property_bool::BY_NAME` -/
def propertyBool : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/property_bool.txt")⟩

/-- `script::BY_NAME` -/
def script : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/script.txt")⟩

/-- `script_extension::BY_NAME` -/
def scriptExtension : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/script_extension.txt")⟩

/-- `sentence_break::BY_NAME` -/
def sentenceBreak : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/sentence_break.txt")⟩

/-- `word_break::BY_NAME` -/
def wordBreak : Thunk (Array (String × Ranges)) :=
  ⟨fun _ => rangeModule (include_str "UnicodeTables/word_break.txt")⟩

/-- `perl_word::PERL_WORD` -/
def perlWord : Thunk Ranges :=
  ⟨fun _ => ((rangeModule (include_str "UnicodeTables/perl_word.txt"))[0]?.map (·.2)).getD #[]⟩

/-- `case_folding_simple::CASE_FOLDING_SIMPLE`: each scalar value with a non-trivial simple case
folding equivalence class, and that class without the key, sorted by key. -/
def caseFoldingSimple : Thunk (Array (Char × Array Char)) :=
  ⟨fun _ => (rows (include_str "UnicodeTables/case_folding_simple.txt")).map fun r =>
    (char r[0]!, (r.extract 1 r.size).map char)⟩

/-- `property_names::PROPERTY_NAMES`: normalized alias, canonical name; sorted by alias. -/
def propertyNames : Thunk (Array (String × String)) :=
  ⟨fun _ => (rows (include_str "UnicodeTables/property_names.txt")).map fun r => (r[0]!, r[1]!)⟩

/-- `property_values::PROPERTY_VALUES`: for each canonical property name, its values as
(normalized alias, canonical value), sorted by alias. -/
def propertyValues : Thunk (Array (String × Array (String × String))) :=
  ⟨fun _ => (sections (include_str "UnicodeTables/property_values.txt")).map fun (n, rs) =>
    (n, rs.map fun r => (r[0]!, r[1]!))⟩

/-- `property_bool::ALPHABETIC`, Rust's `char::is_alphabetic` (the AST parser needs it). -/
def alphabetic : Thunk Ranges := ⟨fun _ => (byName propertyBool.get "Alphabetic").getD #[]⟩

/-- `property_bool::WHITE_SPACE`, Rust's `char::is_whitespace`. -/
def whiteSpace : Thunk Ranges := ⟨fun _ => (byName propertyBool.get "White_Space").getD #[]⟩

/-- `general_category::NUMBER`: the categories `Nd`, `Nl` and `No`. -/
def number : Thunk Ranges := ⟨fun _ => (byName generalCategory.get "Number").getD #[]⟩

end Leangrep.RegexSyntax.UnicodeTables

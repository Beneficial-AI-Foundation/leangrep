import CODE.Leangrep.RegexSyntax.Hir
import CODE.Leangrep.RegexSyntax.UnicodeTables

/-!
Port of `regex-syntax-0.8.11/src/unicode.rs`, with regex-syntax's default features (every
table available): `SimpleCaseFolder`, `ClassQuery` and its canonicalisation, the class
lookup `class` with its helpers (`gencat`, `script`, `ages`, `gcb`, ...), the Perl classes,
`is_word_character` and `symbolic_name_normalize`.

Order: Lean needs a definition before its use, so the name lookups come before `ClassQuery`,
and `class` comes last, after the helpers it calls.

Also here, because Lean modules cannot import each other:
- `is_word_byte` of `lib.rs` (the crate root imports this module);
- Unicode case folding of classes from `hir/mod.rs`: `Interval::case_fold_simple` for
  `ClassUnicodeRange`, `ClassUnicode::case_fold_simple` and `Class::case_fold_simple`, which
  need `SimpleCaseFolder`, while this module needs `Hir.lean`.

Deliberate differences from Rust:
- The errors that occur only when a feature is off are not ported: `CaseFoldError`,
  `UnicodeWordError`, and the `Err` results of `canonical_prop`, `canonical_gencat`,
  `canonical_script` and `property_values`. So `is_word_character` returns a `Bool`, and the
  `try_case_fold_simple` methods are not ported (`case_fold_simple` cannot fail).
  `Error.perlClassNotFound` stays, as `perl_digit`'s result if its table were missing.
- `SimpleCaseFolder.mapping` returns the folder's new state with the mapping (Rust's
  `&mut self`).
- `symbolic_name_normalize_bytes` returns the normalized bytes instead of normalizing in place.
-/
namespace Leangrep.RegexSyntax

/-- `is_word_byte`: whether `b` is in `[_0-9a-zA-Z]`. -/
def isWordByte (b : UInt8) : Bool :=
  b == '_'.toUInt8 || ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) ||
    ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8)

namespace Unicode
open Hir UnicodeTables

/-- An error from a Unicode class lookup. -/
inductive Error where
  | propertyNotFound
  | propertyValueNotFound
  | perlClassNotFound
  deriving BEq, Repr, Inhabited

/-- A traverser of the simple case folding table. Call `mapping` with strictly increasing
scalar values: it then finds most entries without a search. -/
structure SimpleCaseFolder where
  /-- Sorted by key; each key with its simple case folding equivalence class, without it. -/
  table : Array (Char × Array Char)
  /-- The last scalar value looked up. -/
  last : Option Char := none
  /-- The index of the smallest key greater than `last`. -/
  next : Nat := 0
  deriving Inhabited

namespace SimpleCaseFolder

/-- A function, as Rust's `new()`: as a constant it decoded the case folding table when the
program started, on every run (PLAN.md P21.1). -/
def new (_ : Unit) : SimpleCaseFolder := { table := caseFoldingSimple.get }

/-- Rust's `binary_search_by_key` on the keys: `.ok i` if `c` is the key at `i`, else `.error i`
with `i` the index where `c` would be inserted. -/
private def get (self : SimpleCaseFolder) (c : Char) : Except Nat Nat := Id.run do
  let mut lo := 0
  let mut hi := self.table.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let k := self.table[mid]!.1
    if k < c then lo := mid + 1
    else if c < k then hi := mid
    else return .ok mid
  return .error lo

/-- The scalar values that simple case folding makes equivalent to `c`, without `c`; empty if
there are none. `c` must be greater than every earlier argument. -/
def mapping (self : SimpleCaseFolder) (c : Char) : Array Char × SimpleCaseFolder := Id.run do
  if let some last := self.last then
    if c ≤ last then
      return panic! s!"got codepoint U+{c.val} which occurs before last codepoint U+{last.val}" -- unreachable: callers ask in increasing order, as Rust asserts
  let self := { self with last := some c }
  let some (k, v) := self.table[self.next]? | return (#[], self)
  if k == c then return (v, { self with next := self.next + 1 })
  match self.get c with
  | .error i => return (#[], { self with next := i })
  | .ok i => return (self.table[i]!.2, { self with next := i + 1 })

/-- Whether some scalar value in `start..=end` has a non-trivial case folding class. -/
def overlaps (self : SimpleCaseFolder) (start «end» : Char) : Bool := Id.run do
  if «end» < start then return panic! "overlaps: end < start" -- unreachable: callers pass a range, as Rust asserts
  let mut lo := 0
  let mut hi := self.table.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let c := self.table[mid]!.1
    if start ≤ c && c ≤ «end» then return true
    else if «end» < c then hi := mid
    else lo := mid + 1
  return false

end SimpleCaseFolder

/-- A query for a Unicode class: a property name alone (binary properties, and, as UTS#18
allows, general categories and scripts), or a property name with a value. -/
inductive ClassQuery where
  /-- A binary property named by one letter (`\pL`). -/
  | oneLetter (c : Char)
  | binary (name : String)
  | byValue (propertyName propertyValue : String)
  deriving Repr

/-- A `ClassQuery` with canonical names. `byValue` never names `General_Category` or `Script`:
those queries are `generalCategory` and `script`. -/
inductive CanonicalClassQuery where
  | binary (name : String)
  | generalCategory (name : String)
  | script (name : String)
  | byValue (propertyName propertyValue : String)
  deriving BEq, Repr

/-- Normalize a symbolic name (a property name or value alias) as UAX44-LM3 says: drop an
`is` prefix, spaces, `_` and `-`, and every non-ASCII byte, and lower-case ASCII letters. The
result is ASCII. -/
def symbolicNameNormalizeBytes (slice : ByteArray) : ByteArray := Id.run do
  let startsWithIs := slice.size ≥ 2 &&
    (slice[0]! == 'i'.toUInt8 || slice[0]! == 'I'.toUInt8) &&
    (slice[1]! == 's'.toUInt8 || slice[1]! == 'S'.toUInt8)
  let mut out := ByteArray.empty
  for i in [if startsWithIs then 2 else 0 : slice.size] do
    let b := slice[i]!
    if b == ' '.toUInt8 || b == '_'.toUInt8 || b == '-'.toUInt8 then continue
    else if 'A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8 then out := out.push (b + 32)
    else if b ≤ 0x7F then out := out.push b
  -- `isc` is an alias of the general category `Other`; without this, dropping the `is`
  -- prefix would make it `c`.
  if startsWithIs && out.size == 1 && out[0]! == 'c'.toUInt8 then out := "isc".toUTF8
  return out

def symbolicNameNormalize (x : String) : String :=
  String.ofList ((symbolicNameNormalizeBytes x.toUTF8).toList.map (Char.ofNat ·.toNat))

/-- The canonical value for a normalized value alias, among `vals` (from `propertyValues`). -/
def canonicalValue (vals : Array (String × String)) (normalizedValue : String) : Option String :=
  byName vals normalizedValue

/-- The values of a property, by its canonical name. -/
def propertyValues (canonicalPropertyName : String) : Option (Array (String × String)) :=
  byName UnicodeTables.propertyValues.get canonicalPropertyName

/-- The canonical name of a property, by a normalized alias. -/
def canonicalProp (normalizedName : String) : Option String :=
  byName propertyNames.get normalizedName

def canonicalGencat (normalizedValue : String) : Option String :=
  match normalizedValue with
  | "any" => some "Any"
  | "assigned" => some "Assigned"
  | "ascii" => some "ASCII"
  | _ => canonicalValue ((propertyValues "General_Category").getD #[]) normalizedValue

def canonicalScript (normalizedValue : String) : Option String :=
  canonicalValue ((propertyValues "Script").getD #[]) normalizedValue

namespace ClassQuery

def canonicalBinary (name : String) : Except Error CanonicalClassQuery := do
  let norm := symbolicNameNormalize name
  -- `cf` (Format), `sc` (Currency_Symbol) and `lc` (Cased_Letter) are general categories
  -- whose abbreviations are also those of properties (Case_Folding, Script,
  -- Lowercase_Mapping); here they mean the general category.
  if norm != "cf" && norm != "sc" && norm != "lc" then
    if let some canon := canonicalProp norm then return .binary canon
  if let some canon := canonicalGencat norm then return .generalCategory canon
  if let some canon := canonicalScript norm then return .script canon
  throw .propertyNotFound

def canonicalize : ClassQuery → Except Error CanonicalClassQuery
  | .oneLetter c => canonicalBinary (String.singleton c)
  | .binary name => canonicalBinary name
  | .byValue propertyName propertyValue => do
    let propertyName := symbolicNameNormalize propertyName
    let propertyValue := symbolicNameNormalize propertyValue
    let some canonName := canonicalProp propertyName | throw .propertyNotFound
    match canonName with
    | "General_Category" =>
      let some canon := canonicalGencat propertyValue | throw .propertyValueNotFound
      return .generalCategory canon
    | "Script" =>
      let some canon := canonicalScript propertyValue | throw .propertyValueNotFound
      return .script canon
    | _ =>
      let some vals := propertyValues canonName | throw .propertyValueNotFound
      let some canonVal := canonicalValue vals propertyValue | throw .propertyValueNotFound
      return .byValue canonName canonVal

end ClassQuery

/-- A class from a table of scalar value ranges. -/
def hirClass (ranges : Ranges) : ClassUnicode :=
  .new (ranges.map fun (s, e) => .new s e)

/-- The table named `canonical` in a range module's `BY_NAME` list. -/
def propertySet (nameMap : Array (String × Ranges)) (canonical : String) : Option Ranges :=
  byName nameMap canonical

/-- The Unicode-aware class of `\w`. -/
def perlWord (_ : Unit := ()) : Except Error ClassUnicode :=
  .ok (hirClass UnicodeTables.perlWord.get)

/-- The Unicode-aware class of `\s`: the `White_Space` property. -/
def perlSpace (_ : Unit := ()) : Except Error ClassUnicode :=
  .ok (hirClass whiteSpace.get)

/-- The Unicode-aware class of `\d`: the general category `Decimal_Number`. -/
def perlDigit (_ : Unit := ()) : Except Error ClassUnicode :=
  match propertySet generalCategory.get "Decimal_Number" with
  | some r => .ok (hirClass r)
  | none => .error .perlClassNotFound

/-- Whether `c` is in the class of `\w`. ASCII is answered by `isWordByte` alone; Rust searches
the table for non-word ASCII too (same answer, checked for all 128 by suite `syntax-unicode`). -/
def isWordCharacter (c : Char) : Bool :=
  if c.val < 0x80 then isWordByte c.toUInt8 else contains UnicodeTables.perlWord.get c

/-- The canonical ages, oldest first (`age::BY_NAME` is sorted by name instead). -/
def AGES : Array String := #["V1_1", "V2_0", "V2_1", "V3_0", "V3_1", "V3_2", "V4_0", "V4_1",
  "V5_0", "V5_1", "V5_2", "V6_0", "V6_1", "V6_2", "V6_3", "V7_0", "V8_0", "V9_0", "V10_0",
  "V11_0", "V12_0", "V12_1", "V13_0", "V14_0", "V15_0", "V15_1", "V16_0"]

/-- The sets of scalar values added by each Unicode version up to `canonicalAge`, oldest first.
Suite `syntax-unicode` checks Rust's assertion that `AGES` lists every table of the module. -/
def ages (canonicalAge : String) : Except Error (Array Ranges) := do
  let some i := AGES.findIdx? (· == canonicalAge) | throw .propertyValueNotFound
  return (AGES.extract 0 (i + 1)).map fun a => (propertySet UnicodeTables.age.get a).getD #[]

/-- The class of the table `name` of a range module, or `err` if there is none (Rust's
`property_set(BY_NAME, name).map(hir_class).ok_or(err)`, repeated by each helper below). -/
private def tableClass (nameMap : Array (String × Ranges)) (name : String) (err : Error) :
    Except Error ClassUnicode :=
  match propertySet nameMap name with
  | some r => .ok (hirClass r)
  | none => .error err

/-- The class of a general category, by canonical name. -/
def gencat (canonicalName : String) : Except Error ClassUnicode :=
  match canonicalName with
  | "Decimal_Number" => perlDigit ()
  | "ASCII" => .ok (hirClass #[('\x00', '\x7F')])
  | "Any" => .ok (hirClass #[('\x00', Char.ofNat 0x10FFFF)])
  -- Rust's `gencat("Unassigned")`, which ends in the table lookup below.
  | "Assigned" => return (← tableClass UnicodeTables.generalCategory.get "Unassigned"
      .propertyValueNotFound).negate
  | name => tableClass UnicodeTables.generalCategory.get name .propertyValueNotFound

/-- The class of a script, by canonical name. -/
def script (canonicalName : String) : Except Error ClassUnicode :=
  tableClass UnicodeTables.script.get canonicalName .propertyValueNotFound

/-- The class of a script extension, by canonical name. -/
def scriptExtension (canonicalName : String) : Except Error ClassUnicode :=
  tableClass UnicodeTables.scriptExtension.get canonicalName .propertyValueNotFound

/-- The class of a binary property, by canonical name. -/
def boolProperty (canonicalName : String) : Except Error ClassUnicode :=
  match canonicalName with
  | "Decimal_Number" => perlDigit ()
  | "White_Space" => perlSpace ()
  | name => tableClass UnicodeTables.propertyBool.get name .propertyNotFound

/-- The class of a `Grapheme_Cluster_Break` value, by canonical name. -/
def gcb (canonicalName : String) : Except Error ClassUnicode :=
  tableClass UnicodeTables.graphemeClusterBreak.get canonicalName .propertyValueNotFound

/-- The class of a `Word_Break` value, by canonical name. -/
def wb (canonicalName : String) : Except Error ClassUnicode :=
  tableClass UnicodeTables.wordBreak.get canonicalName .propertyValueNotFound

/-- The class of a `Sentence_Break` value, by canonical name. -/
def sb (canonicalName : String) : Except Error ClassUnicode :=
  tableClass UnicodeTables.sentenceBreak.get canonicalName .propertyValueNotFound

/-- The Unicode class a query names (`\pL`, `\p{Greek}`, `\p{age=6.0}`, ...). -/
def «class» (query : ClassQuery) : Except Error ClassUnicode := do
  match ← query.canonicalize with
  | .binary name => boolProperty name
  | .generalCategory name => gencat name
  | .script name => script name
  | .byValue "Age" value =>
    let mut cls := ClassUnicode.empty
    for set in ← ages value do
      cls := cls.union (hirClass set)
    return cls
  | .byValue "Script_Extensions" value => scriptExtension value
  | .byValue "Grapheme_Cluster_Break" value => gcb value
  | .byValue "Sentence_Break" value => sb value
  | .byValue "Word_Break" value => wb value
  | _ => throw .propertyNotFound

end Unicode

open Unicode

/-- Append to `ranges` every scalar value that simple case folding makes equivalent to a member
of the range, as single-value ranges (Rust's `Interval::case_fold_simple` for this type). -/
def Hir.ClassUnicodeRange.caseFoldSimple (self : ClassUnicodeRange)
    (ranges : Array ClassUnicodeRange) : Array ClassUnicodeRange := Id.run do
  let mut folder := SimpleCaseFolder.new ()
  if !folder.overlaps self.start self.end then return ranges
  let mut ranges := ranges
  -- ponytail: asks the folder about every scalar value of the range, as Rust does (about
  -- 35 ms for a class that spans them all, `(?i)\W`); walk the folding table's keys inside
  -- the range instead, which gives the same result.
  for cp in [self.start.toNat : self.end.toNat + 1] do
    -- Rust's `filter_map(char::from_u32)`: skip the surrogates.
    if cp.isValidChar then
      let (m, f) := folder.mapping (Char.ofNat cp)
      folder := f
      for c in m do ranges := ranges.push (.new c c)
  return ranges

/-- Add every simple case folding variant of every member. -/
def Hir.ClassUnicode.caseFoldSimple (self : ClassUnicode) : ClassUnicode :=
  ⟨self.set.caseFoldSimple ClassUnicodeRange.caseFoldSimple⟩

/-- Add every case variant of every member; a byte class only maps ASCII letters. -/
def Hir.Class.caseFoldSimple : Class → Class
  | .unicode x => .unicode x.caseFoldSimple
  | .bytes x => .bytes x.caseFoldSimple

end Leangrep.RegexSyntax

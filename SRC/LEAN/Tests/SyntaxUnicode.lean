import CODE.Leangrep.RegexSyntax.Unicode
import CODE.Leangrep.RegexSyntax.Ast.Parse
import Tests.Golden
import Tests.Harness

/-!
Suite `syntax-unicode` (PLAN.md P2.7, P2.8): every query of
`testdata/golden/unicode-class.jsonl` against `Unicode.class` (format in TESTING.md section 3);
the decoded Unicode tables against
`Leangrep/RegexSyntax/UnicodeTables/manifest.txt` and the order binary search needs; the tests
`simple_fold_k`, `simple_fold_a`, `range_contains`, `regression_466`, `sym_normalize`,
`valid_utf8_symbolic` of `regex-syntax-0.8.11/src/unicode.rs` and `class_case_fold_unicode` of
`src/hir/mod.rs`; and checks of the Perl classes, of `SimpleCaseFolder`'s fast path against a
plain lookup, and of a few `ClassQuery` canonicalisations.
-/
namespace Tests.SyntaxUnicode
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Unicode Leangrep.RegexSyntax.Hir
open Leangrep.RegexSyntax.UnicodeTables (Ranges byName)

def c (n : Nat) : Char := Char.ofNat n

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- Sorted by name, no duplicates. -/
def namesSorted [Inhabited α] (xs : Array (String × α)) : Bool :=
  (List.range (xs.size - 1)).all fun i => xs[i]!.1 < xs[i + 1]!.1

/-- Each range has `start ≤ end`, and each ends before the next starts. -/
def rangesOk (rs : Ranges) : Bool :=
  rs.all (fun (s, e) => s ≤ e) &&
    (List.range (rs.size - 1)).all fun i => rs[i]!.2 < rs[i + 1]!.1

def rangeModules : List (String × Thunk (Array (String × Ranges))) := [
  ("age", UnicodeTables.age), ("general_category", UnicodeTables.generalCategory),
  ("grapheme_cluster_break", UnicodeTables.graphemeClusterBreak),
  ("property_bool", UnicodeTables.propertyBool), ("script", UnicodeTables.script),
  ("script_extension", UnicodeTables.scriptExtension),
  ("sentence_break", UnicodeTables.sentenceBreak), ("word_break", UnicodeTables.wordBreak)]

/-- The decoded size of the table `name` of `module`, if the module and table exist. -/
def decodedSize (module name : String) : Option Nat :=
  match module, name with
  | "perl_word", "PERL_WORD" => some UnicodeTables.perlWord.get.size
  | "case_folding_simple", "CASE_FOLDING_SIMPLE" => some UnicodeTables.caseFoldingSimple.get.size
  | "property_names", "PROPERTY_NAMES" => some UnicodeTables.propertyNames.get.size
  | "property_values", _ => (byName UnicodeTables.propertyValues.get name).map (·.size)
  | _, _ => (rangeModules.lookup module).bind fun m => (byName m.get name).map (·.size)

def manifest : TestM Unit := do
  let text ← IO.FS.readFile "CODE/Leangrep/RegexSyntax/UnicodeTables/manifest.txt"
  let entries := (text.splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | [m, n, k] => k.toNat?.map (m, n, ·)
    | _ => none
  check "manifest: at least 500 tables" (entries.length ≥ 500) s!"{entries.length}"
  for (m, n, k) in entries do
    checkEq s!"manifest {m} {n}" (decodedSize m n) (some k)
  -- Nothing decoded that the manifest does not list, and the order binary search needs.
  let count (m : String) := (entries.filter (·.1 == m)).length
  for (m, t) in rangeModules do
    checkEq s!"{m}: table count" t.get.size (count m)
    check s!"{m}: names sorted" (namesSorted t.get)
    check s!"{m}: ranges sorted and disjoint" (t.get.all (rangesOk ·.2))
  checkEq "property_values: property count" UnicodeTables.propertyValues.get.size
    (count "property_values")
  check "property_values: names sorted" (namesSorted UnicodeTables.propertyValues.get)
  check "property_values: aliases sorted" (UnicodeTables.propertyValues.get.all (namesSorted ·.2))
  check "property_names: aliases sorted" (namesSorted UnicodeTables.propertyNames.get)
  check "perl_word: ranges sorted and disjoint" (rangesOk UnicodeTables.perlWord.get)
  let cf := UnicodeTables.caseFoldingSimple.get
  check "case_folding_simple: keys sorted"
    ((List.range (cf.size - 1)).all fun i => cf[i]!.1 < cf[i + 1]!.1)
  check "case_folding_simple: no empty class" (cf.all (!·.2.isEmpty))

def simpleFoldOk (ch : Char) : List Char := ((SimpleCaseFolder.new ()).mapping ch).1.toList

def containsCaseMap (s e : Char) : Bool := (SimpleCaseFolder.new ()).overlaps s e

def simpleFold : TestM Unit := do
  checkEq "simple_fold_k 1" (simpleFoldOk 'k') ['K', c 0x212A]
  checkEq "simple_fold_k 2" (simpleFoldOk 'K') ['k', c 0x212A]
  checkEq "simple_fold_k 3" (simpleFoldOk (c 0x212A)) ['K', 'k']
  checkEq "simple_fold_a 1" (simpleFoldOk 'a') ['A']
  checkEq "simple_fold_a 2" (simpleFoldOk 'A') ['a']
  check "range_contains 1" (containsCaseMap 'A' 'A')
  check "range_contains 2" (containsCaseMap 'Z' 'Z')
  check "range_contains 3" (containsCaseMap 'A' 'Z')
  check "range_contains 4" (containsCaseMap '@' 'A')
  check "range_contains 5" (containsCaseMap 'Z' '[')
  check "range_contains 6" (containsCaseMap '☃' (c 0x2C00))
  check "range_contains 7" (!containsCaseMap '[' '[')
  check "range_contains 8" (!containsCaseMap '[' '`')
  check "range_contains 9" (!containsCaseMap '☃' '☃')
  -- The folder's fast path (lookups in increasing order) gives what a search of the table
  -- gives, for every scalar value up to U+1FFFF (every key of the table is below it).
  let table := UnicodeTables.caseFoldingSimple.get
  let mut folder := SimpleCaseFolder.new ()
  let mut bad : Option Nat := none
  for cp in [0:0x20000] do
    if cp.isValidChar && bad.isNone then
      let ch := Char.ofNat cp
      let (m, f) := folder.mapping ch
      folder := f
      if m != (((table.binSearch (ch, #[]) (·.1 < ·.1)).map (·.2)).getD #[]) then
        bad := some cp
  checkEq "mapping in increasing order agrees with a search" bad none

def regression466 : TestM Unit := do
  checkEq "regression_466" (ClassQuery.oneLetter 'C').canonicalize (.ok (.generalCategory "Other"))
  -- A few more canonicalisations, with the expected names read from the tables.
  let cases : List (ClassQuery × Except Unicode.Error CanonicalClassQuery) := [
    (.oneLetter 'L', .ok (.generalCategory "Letter")),
    (.binary "Greek", .ok (.script "Greek")),
    (.binary "Is_Alphabetic", .ok (.binary "Alphabetic")),
    (.binary "sc", .ok (.generalCategory "Currency_Symbol")),
    -- `isc` names a property (ISO_Comment) before it can name the category `Other`.
    (.binary "isc", .ok (.binary "ISO_Comment")),
    (.binary "any", .ok (.generalCategory "Any")),
    (.binary "nope", .error .propertyNotFound),
    (.byValue "gc" "Lu", .ok (.generalCategory "Uppercase_Letter")),
    (.byValue "sc" "grek", .ok (.script "Greek")),
    (.byValue "scx" "Greek", .ok (.byValue "Script_Extensions" "Greek")),
    (.byValue "age" "6.0", .ok (.byValue "Age" "V6_0")),
    (.byValue "Word_Break" "nope", .error .propertyValueNotFound),
    (.byValue "gc" "nope", .error .propertyValueNotFound),
    (.byValue "nope" "Lu", .error .propertyNotFound)]
  for (q, expected) in cases do
    checkEq s!"canonicalize {repr q}" q.canonicalize expected

def symNormalize : TestM Unit := do
  let cases := [("Line_Break", "linebreak"), ("Line-break", "linebreak"),
    ("linebreak", "linebreak"), ("BA", "ba"), ("ba", "ba"), ("Greek", "greek"),
    ("isGreek", "greek"), ("IS_Greek", "greek"), ("isc", "isc"), ("is c", "isc"),
    ("is_c", "isc")]
  for (x, y) in cases do
    checkEq s!"sym_normalize {x}" (symbolicNameNormalize x) y
  checkEq "valid_utf8_symbolic"
    (symbolicNameNormalizeBytes ⟨#[0x61, 0x62, 0x63, 0xFF, 0x78, 0x79, 0x7A]⟩).toList
    "abcxyz".toUTF8.toList

def uclass (rs : List (Char × Char)) : ClassUnicode := .new (rs.toArray.map fun (s, e) => .new s e)

def classCaseFoldUnicode : TestM Unit := do
  let cases : List (List (Char × Char) × List (Char × Char)) := [
    ([('C', 'F'), ('A', 'G'), ('D', 'J'), ('A', 'C'), ('M', 'P'), ('L', 'S'), ('c', 'f')],
      [('A', 'J'), ('L', 'S'), ('a', 'j'), ('l', 's'), (c 0x17F, c 0x17F)]),
    ([('A', 'Z')], [('A', 'Z'), ('a', 'z'), (c 0x17F, c 0x17F), (c 0x212A, c 0x212A)]),
    ([('a', 'z')], [('A', 'Z'), ('a', 'z'), (c 0x17F, c 0x17F), (c 0x212A, c 0x212A)]),
    ([('A', 'A'), ('_', '_')], [('A', 'A'), ('_', '_'), ('a', 'a')]),
    ([('A', 'A'), ('=', '=')], [('=', '='), ('A', 'A'), ('a', 'a')]),
    ([('\x00', '\x10')], [('\x00', '\x10')]),
    ([('k', 'k')], [('K', 'K'), ('k', 'k'), (c 0x212A, c 0x212A)]),
    ([('@', '@')], [('@', '@')])]
  for (cls, expected) in cases do
    checkEq s!"class_case_fold_unicode {cls}" (uclass cls).caseFoldSimple (uclass expected)
  -- `Class` dispatches to the right folder.
  checkEq "Class.caseFoldSimple unicode" (Class.unicode (uclass [('k', 'k')])).caseFoldSimple
    (.unicode (uclass [('K', 'K'), ('k', 'k'), (c 0x212A, c 0x212A)]))
  checkEq "Class.caseFoldSimple bytes"
    (Class.bytes (.new #[.new 'k'.toUInt8 'k'.toUInt8])).caseFoldSimple
    (.bytes (.new #[.new 'K'.toUInt8 'K'.toUInt8, .new 'k'.toUInt8 'k'.toUInt8]))
  -- Folding skips the surrogates inside a range and goes on past them (fullwidth letters).
  checkEq "fold across the surrogate gap" (uclass [(c 0xD000, c 0xFF3A)]).caseFoldSimple
    (uclass [(c 0xD000, c 0xFF3A), (c 0xFF41, c 0xFF5A)])
  -- The whole range of scalar values folds to itself.
  let all := uclass [('\x00', c 0x10FFFF)]
  checkEq "fold of every scalar value" all.caseFoldSimple all

def perlClasses : TestM Unit := do
  let ranges (r : Except Unicode.Error ClassUnicode) : Nat := match r with
    | .ok cls => cls.ranges.size
    | .error _ => 0
  checkEq "perl_word ranges" (ranges (perlWord ())) 796
  checkEq "perl_space ranges" (ranges (perlSpace ())) 10
  checkEq "perl_digit ranges" (ranges (perlDigit ())) 71
  checkEq "perl_space first" ((perlSpace ()).toOption.map (·.ranges[0]!)) (some (.new '\t' '\r'))
  checkEq "perl_digit first" ((perlDigit ()).toOption.map (·.ranges[0]!)) (some (.new '0' '9'))
  for ch in ['a', 'Z', '0', '_', 'é', 'β', c 0x300, c 0x1E900] do
    check s!"is_word_character {ch.val}" (isWordCharacter ch)
  for ch in [' ', '-', '\x00', '☃', c 0x2028, c 0x10FFFF] do
    check s!"not is_word_character {ch.val}" (!isWordCharacter ch)
  -- `is_word_byte`, `is_word_character`'s ASCII shortcut, agrees with the `\w` table.
  for b in [0:128] do
    checkEq s!"is_word_byte {b}" (isWordByte b.toUInt8)
      (UnicodeTables.contains UnicodeTables.perlWord.get (c b))

/-- P12.9: the ASCII paths of `isWordCharacter`, `isAlphabetic` and `isAlphanumeric` against
the tables alone (`\w`; `Alphabetic`; `Alphabetic` or general category `N`) for all 128 ASCII
scalar values, and the table path above them. -/
def asciiPaths : TestM Unit := do
  let tbl (t : Ranges) (ch : Char) := UnicodeTables.contains t ch
  let num := (propertySet UnicodeTables.generalCategory.get "Number").getD #[]
  check "general category Number found" (!num.isEmpty)
  for n in (List.range 128) ++ [0x80, 0xAA, 0xB2, 0xBD, 0xE9, 0x3B2, 0x660, 0x2028, 0x1E900] do
    let ch := c n
    checkEq s!"isWordCharacter {n}" (isWordCharacter ch) (tbl UnicodeTables.perlWord.get ch)
    checkEq s!"isAlphabetic {n}" (Ast.Parse.isAlphabetic ch)
      (tbl UnicodeTables.alphabetic.get ch)
    checkEq s!"isAlphanumeric {n}" (Ast.Parse.isAlphanumeric ch)
      (tbl UnicodeTables.alphabetic.get ch || tbl num ch)

/-- The query the translator hands `class` for a parsed `\p` class (`hir_unicode_class`). -/
def queryOf : Ast.ClassUnicodeKind → ClassQuery
  | .oneLetter ch => .oneLetter ch
  | .named name => .binary name
  | .namedValue _ name value => .byValue name value

/-- The translator's `ErrorKind` name for a lookup error (`convert_unicode_class_error`). -/
def errorName : Unicode.Error → String
  | .propertyNotFound => "UnicodePropertyNotFound"
  | .propertyValueNotFound => "UnicodePropertyValueNotFound"
  | .perlClassNotFound => "UnicodePerlClassNotFound"

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- What the oracle records for a class: its range count and the FNV-1a hash, in 16 hex digits,
of its ranges written `<start>-<end>\n` in hex. -/
def classSummary (cls : ClassUnicode) : String × Nat × String :=
  let text := String.join (cls.ranges.toList.map fun r => s!"{hex r.start.toNat}-{hex r.end.toNat}\n")
  let h := hex (Golden.fnv1a64 text.toUTF8).toNat
  ("", cls.ranges.size, String.ofList (List.replicate (16 - h.length) '0') ++ h)

/-- Every record of `unicode-class.jsonl`: parse the pattern, look the class up, and compare
the range count and hash, or the error. -/
def golden : TestM Unit := do
  let records ← Golden.load "unicode-class"
  IO.println s!"syntax-unicode: {records.size} golden queries loaded"
  check "unicode-class: at least 600 queries" (records.size ≥ 600) s!"{records.size}"
  for j in records do
    let some pattern := (j.getObjValAs? String "pattern").toOption
      | check "unicode-class: record without a pattern" false (j.compress)
    let want : String × Nat × String := match j.getObjValAs? String "error" with
      | .ok e => (e, 0, "")
      | .error _ => ("", (j.getObjValAs? Nat "ranges").toOption.getD 0,
          (j.getObjValAs? String "hash").toOption.getD "")
    let got : String × Nat × String := match Ast.parse {} pattern with
      | .ok (.classUnicode cu) => match Unicode.class (queryOf cu.kind) with
        | .ok cls => classSummary cls
        | .error e => (errorName e, 0, "")
      | .ok _ => ("not a Unicode class", 0, "")
      | .error e => (s!"parse error {repr e.kind}", 0, "")
    checkEq s!"unicode-class {pattern}" got want

/-- Rust's assertion in `ages`: `AGES` names every table of the age module. -/
def agesInSync : TestM Unit := do
  checkEq "AGES: one per age table" AGES.size UnicodeTables.age.get.size
  for a in AGES do
    check s!"AGES: {a} is an age table" (byName UnicodeTables.age.get a).isSome

def run : TestM Unit := do
  golden
  agesInSync
  manifest
  simpleFold
  regression466
  symNormalize
  classCaseFoldUnicode
  perlClasses
  asciiPaths

end Tests.SyntaxUnicode

import CODE.Leangrep.RegexAutomata.Util.Start
import CODE.Leangrep.RegexAutomata.Dfa.Special
import CODE.Leangrep.RegexAutomata.Dfa.Start
import CODE.Leangrep.RegexAutomata.Dfa.Dense
import CODE.Leangrep.RegexAutomata.Dfa.Sparse
import CODE.Leangrep.RegexAutomata.Dfa.Search
import CODE.Leangrep.RegexAutomata.Dfa.Determinize
import Tests.Harness
import Tests.Golden

/-!
Suite `automata-dfa` (PLAN.md P15.2): the four tests of
`regex-automata-0.4.15/src/util/start.rs` and `padding` of `util/wire.rs`, ported; every wire
reader on an accepted buffer and on one a byte too short; `Special.fromBytes` on a valid
layout and on one layout per error branch of `validate`; `StartByteMap`, `StartKind` and
`Flags`. Error texts are Rust's `Display` strings, read off `wire.rs` and `special.rs`.

P15.3: the sparse DFAs of `testdata/dfa/` read by `Sparse.DFA.fromBytes` against
`testdata/golden/sparse-dfa.jsonl` (whole files, prefixes, corruptions), and the methods of the
`Automaton` impl that are not searches on the grapheme DFA.

P15.4: `trySearchFwd` and `trySearchRev` on the three DFAs against
`testdata/golden/dfa-search.jsonl` (corpus `scripts/dfa-search-corpus.py`); the accelerator
searches, which these DFAs never run, and the quit error of a start state, directly.

P16.1: dense DFAs built from the lines of `scripts/dfa-corpus.txt`, against
`testdata/golden/dfa.jsonl`: the `{:#?}` form (premultiplied IDs) and the state length, or
the error's text. Each DFA built also passes `Special.validate` and `validateStateLen`, which
Rust asserts in `shuffle`. `errors_with_unicode_word_boundary` of `dense.rs`, and the doc
examples of `always_match` and `never_match`.

P16.2: the corpus lines with `accelerate` (Rust's default), with a check of what they cover
(states with one, two and three needles, accelerated match, start and normal states, and
none); `quit_fwd` (its first assertion), `quit_rev` and `unicode_word_implicitly_works` of
`tests/dfa/api.rs`; `heuristic_unicode_reverse` of `dense.rs`. Not ported: `quit_panics`
(Rust panics in the `quit` setter; the Lean configuration is a structure update).

P16.3: the corpus lines with `minimize`, among them a minimized twin of every line without
`accelerate` or `minimize` whose DFA has a match state; `minimize_sets_correct_match_states`
of `tests/dfa/regression.rs`.

P16.4: every corpus line's dense and sparse serialisations (length and FNV-1a hash) against
the records; three DFAs built here equal to bstr's files byte for byte; a sparse DFA read
back from its bytes writes the same bytes; `heuristic_unicode_forward`,
`heuristic_unicode_reverse` and `regression_start_state_not_match` of `sparse.rs`, and
`universal_start_search` of `tests/dfa/api.rs`. Not ported (no dense reader, D-024):
`roundtrip_never_match`, `roundtrip_always_match`, `regression_validation_order` and
`regression_start_state_not_match` of `dense.rs`.
-/
namespace Tests.AutomataDfa
open Leangrep.RegexAutomata (Input StateID PatternID Anchored)
open Leangrep.RegexAutomata.Util.Wire
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap Config)
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Dfa (Special StartKind Flags DEAD)

/-- An `Except` as a string, so results compare and print. -/
def res [Repr α] : Except DeserializeError α → String
  | .ok a => s!"ok {repr a}"
  | .error e => s!"error {e}"

def bytes (l : List Nat) : ByteArray := ⟨l.toArray.map (·.toUInt8)⟩
def le32 (n : Nat) : List Nat := [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]
def sid (n : Nat) : StateID := StateID.must n

/-! ### `util/start.rs` -/

def startOf (fwd : Bool) (haystack : String) (start «end» : Nat) : Start :=
  let smap := StartByteMap.new LookMatcher.new
  let input := (Input.new haystack.toUTF8).setRange start «end»
  let config := if fwd then Config.fromInputForward input else Config.fromInputReverse input
  config.getLookBehind.elim .text smap.get

def startTests : TestM Unit := do
  checkEq "start_fwd_done_range" (startOf true "" 1 0) .text
  checkEq "start_rev_done_range" (startOf false "" 1 0) .text
  for (h, s, e, want) in [("", 0, 0, Start.text), ("abc", 0, 3, .text), ("\nabc", 0, 3, .text),
      ("\nabc", 1, 3, .lineLF), ("\rabc", 1, 3, .lineCR), ("abc", 1, 3, .wordByte),
      (" abc", 1, 3, .nonWordByte)] do
    checkEq s!"start_fwd {repr h} {s}..{e}" (startOf true h s e) want
  for (h, s, e, want) in [("", 0, 0, Start.text), ("abc", 0, 3, .text), ("abc\n", 0, 4, .text),
      ("abc\nz", 0, 3, .lineLF), ("abc\rz", 0, 3, .lineCR), ("abc", 0, 2, .wordByte),
      ("abc ", 0, 3, .nonWordByte)] do
    checkEq s!"start_rev {repr h} {s}..{e}" (startOf false h s e) want
  let cfg := (Config.new.setLookBehind (some 7)).setAnchored .yes
  checkEq "config setters" (cfg.getLookBehind, cfg.getAnchored == .yes) (some 7, true)
  checkEq "config forward anchored"
    ((Config.fromInputForward ({ Input.new "ab".toUTF8 with anchored := .yes }.setRange 1)).getAnchored == .yes)
    true

def startByteMapTests : TestM Unit := do
  let dflt := StartByteMap.new LookMatcher.new
  let expect (lineterm : Option Char) (b : Nat) : Start :=
    if lineterm.any (·.toNat == b) then .customLineTerminator
    else if b == 10 then .lineLF else if b == 13 then .lineCR
    else if b == '_'.toNat || ('0'.toNat ≤ b && b ≤ '9'.toNat) || ('A'.toNat ≤ b && b ≤ 'Z'.toNat)
      || ('a'.toNat ≤ b && b ≤ 'z'.toNat) then .wordByte
    else .nonWordByte
  checkEq "StartByteMap.new default" dflt.map ((Array.range 256).map (expect none))
  let a := StartByteMap.new (LookMatcher.new.setLineTerminator 'a'.toUInt8)
  checkEq "StartByteMap.new terminator a" a.map ((Array.range 256).map (expect (some 'a')))
  checkEq "StartByteMap.new terminator \\r" (StartByteMap.new (LookMatcher.new.setLineTerminator 13)).map
    dflt.map
  let enc := ByteArray.mk (a.map.map (·.asU8))
  checkEq "StartByteMap.fromBytes" (res (StartByteMap.fromBytes (bytes [9] ++ enc) 1))
    (res (.ok (a, 256) : Except DeserializeError _))
  checkEq "StartByteMap.fromBytes short" (res (StartByteMap.fromBytes (enc.extract 0 255) 0))
    "error buffer is too small to read start byte map"
  checkEq "StartByteMap.fromBytes invalid" (res (StartByteMap.fromBytes (enc.set! 200 6) 0))
    "error found invalid starting configuration"
  checkEq "Start.fromUsize" ((List.range 7).map Start.fromUsize)
    [some .nonWordByte, some .wordByte, some .text, some .lineLF, some .lineCR,
     some .customLineTerminator, none]
  checkEq "Start.asUsize" ([Start.nonWordByte, .wordByte, .text, .lineLF, .lineCR,
    .customLineTerminator].map (·.asUsize)) (List.range Start.len)

/-! ### `util/wire.rs` -/

def paddingTest : TestM Unit := do
  checkEq "padding" ([8, 9, 10, 11, 12, 13, 14, 15, 16].map paddingLen) [0, 3, 2, 1, 0, 3, 2, 1, 0]

def readers : TestM Unit := do
  let buf := bytes [0xAA, 0x34, 0x12, 0x78, 0x56, 0xFF]
  checkEq "try_read_u16" (res (tryReadU16 buf 1 "w")) "ok (4660, 2)"
  checkEq "try_read_u16 short" (res (tryReadU16 buf 5 "w")) "error buffer is too small to read w"
  checkEq "try_read_u32" (res (tryReadU32 buf 1 "w")) "ok (1450709556, 4)"
  checkEq "try_read_u32 short" (res (tryReadU32 buf 3 "w")) "error buffer is too small to read w"
  checkEq "try_read_u16_as_usize" (res (tryReadU16AsUsize buf 4 "w")) "ok (65366, 2)"
  checkEq "try_read_u16_as_usize short" (res (tryReadU16AsUsize buf 5 "w"))
    "error buffer is too small to read w"
  checkEq "try_read_u32_as_usize" (res (tryReadU32AsUsize buf 2 "w")) s!"ok ({0xFF567812}, 4)"
  checkEq "try_read_u32_as_usize short" (res (tryReadU32AsUsize buf 3 "w"))
    "error buffer is too small to read w"
  let b128 := bytes ((List.range 16).map (· + 1))
  checkEq "try_read_u128 short" (res (tryReadU128 (b128.extract 0 15) 0 "w"))
    "error buffer is too small to read w"
  checkEq "read_u16, read_u32" (readU16 buf 0, readU16 buf 1, readU32 buf 2) (0x34AA, 0x1234, 0xFF567812)
  let ids := bytes (le32 7 ++ le32 0x7FFFFFFE ++ le32 0x7FFFFFFF ++ le32 0xFFFFFFFF)
  checkEq "read_state_id" (res (readStateId ids 0 "w")) "ok (StateID(7), 4)"
  checkEq "read_state_id max" (res (readStateId ids 4 "w")) "ok (StateID(2147483646), 4)"
  checkEq "read_state_id too big" (res (readStateId ids 8 "the id"))
    "error failed to read state ID for the id: failed to create StateID from 2147483647, which exceeds StateID(2147483646)"
  checkEq "try_read_state_id" (res (tryReadStateId ids 12 "w"))
    "error failed to read state ID for w: failed to create StateID from 4294967295, which exceeds StateID(2147483646)"
  checkEq "try_read_state_id short" (res (tryReadStateId ids 13 "the id"))
    "error buffer is too small to read the id"
  checkEq "read_state_id_unchecked" (readStateIdUnchecked ids 8).1.asUsize 0x7FFFFFFF
  checkEq "read_pattern_id" (res (readPatternId ids 0 "w")) "ok (PatternID(7), 4)"
  checkEq "read_pattern_id too big" (res (readPatternId ids 8 "pid"))
    "error failed to read pattern ID for pid: failed to create PatternID from 2147483647, which exceeds PatternID(2147483646)"
  checkEq "read_pattern_id_unchecked" (readPatternIdUnchecked ids 12).1.asUsize 0xFFFFFFFF

def headerReaders : TestM Unit := do
  let lbl := "rust-regex-automata-dfa-sparse".toUTF8 ++ bytes [0, 0]
  checkEq "read_label" (res (readLabel (bytes [1] ++ lbl) 1 "rust-regex-automata-dfa-sparse")) "ok 32"
  checkEq "read_label other" (res (readLabel lbl 0 "rust-regex-automata-dfa-dense"))
    "error label mismatch: start of serialized object should contain a NUL terminated \"rust-regex-automata-dfa-dense\" label, but a different label was found"
  checkEq "read_label no NUL" (res (readLabel (bytes (List.replicate 256 0x61 ++ [0])) 0 "a"))
    "error could not find NUL terminated label at start of serialized object"
  checkEq "read_label short padding" (res (readLabel (bytes [0x61, 0x62, 0x63, 0x64, 0x65, 0]) 0 "abcde"))
    "error could not find properly sized label at start of serialized object"
  checkEq "read_label fooba" (res (readLabel ("fooba".toUTF8 ++ bytes [0, 0, 0]) 0 "fooba")) "ok 8"
  checkEq "read_endianness_check" (res (readEndiannessCheck (bytes [0xFF, 0xFE, 0, 0]) 0)) "ok 4"
  checkEq "read_endianness_check swapped" (res (readEndiannessCheck (bytes [0, 0, 0xFE, 0xFF]) 0))
    "error endianness mismatch: expected 0xFEFF but got 0xFFFE0000. (Are you trying to load an object serialized with a different endianness?)"
  checkEq "read_endianness_check short" (res (readEndiannessCheck (bytes [0xFF, 0xFE, 0]) 0))
    "error buffer is too small to read endianness check"
  checkEq "read_version" (res (readVersion (bytes (le32 2)) 0 2)) "ok 4"
  checkEq "read_version other" (res (readVersion (bytes (le32 3)) 0 2))
    "error unsupported version: expected version 2 but found version 3"
  checkEq "read_version short" (res (readVersion (bytes [2, 0, 0]) 0 2))
    "error buffer is too small to read version"

def arithmetic : TestM Unit := do
  let big := 2 ^ 64 - 1
  checkEq "mul" (res (mul 3 5 "m"), res (mul (2 ^ 32) (2 ^ 32) "m"))
    ("ok 15", "error arithmetic overflow for m")
  checkEq "add" (res (add big 0 "a"), res (add big 1 "a")) (s!"ok {big}", "error arithmetic overflow for a")
  checkEq "shl" (res (shl 3 4 "s"), res (shl 3 63 "s"), res (shl 1 64 "s"))
    ("ok 48", s!"ok {2 ^ 63}", "error arithmetic overflow for s")
  checkEq "other kinds' text"
    ([DeserializeError.invalidUsize "x", .alignmentMismatch 4 0x1F3].map toString)
    ["x is too big to fit in a usize",
     "alignment mismatch: slice starts at address 0x1F3, which is not aligned to a 4 byte boundary"]

/-! ### `dfa/special.rs` -/

/-- A `Special` from eight IDs in Rust's field order. -/
def mk (l : List Nat) : Special :=
  let g (i : Nat) := sid (l.getD i 0)
  { max := g 0, quitId := g 1, minMatch := g 2, maxMatch := g 3, minAccel := g 4,
    maxAccel := g 5, minStart := g 6, maxStart := g 7 }

def encode (l : List Nat) : ByteArray := bytes (l.flatMap le32)

def specialTests : TestM Unit := do
  let valid := [7, 1, 2, 3, 4, 5, 6, 7]
  checkEq "Special.fromBytes valid" (res (Special.fromBytes (bytes [0] ++ encode valid) 1))
    (res (.ok (mk valid, 32) : Except DeserializeError _))
  checkEq "Special.fromBytes no special" (res (Special.fromBytes (encode [0, 0, 0, 0, 0, 0, 0, 0]) 0))
    (res (.ok (mk [], 32) : Except DeserializeError _))
  checkEq "Special.fromBytes short" (res (Special.fromBytes ((encode valid).extract 0 31) 0))
    "error buffer is too small to read special states"
  checkEq "Special.fromBytes bad id"
    (res (Special.fromBytes (encode [7, 1, 2, 3, 4, 5, 6, 0x80000000]) 0))
    "error failed to read state ID for special max start id: failed to create StateID from 2147483648, which exceeds StateID(2147483646)"
  -- One layout per `err!` of `validate`, in its order.
  let cases : List (List Nat × String) := [
    ([7, 1, 0, 3, 4, 5, 6, 7], "min_match is DEAD, but max_match is not"),
    ([7, 1, 2, 0, 4, 5, 6, 7], "max_match is DEAD, but min_match is not"),
    ([7, 1, 2, 3, 0, 5, 6, 7], "min_accel is DEAD, but max_accel is not"),
    ([7, 1, 2, 3, 4, 0, 6, 7], "max_accel is DEAD, but min_accel is not"),
    ([7, 1, 2, 3, 4, 5, 0, 7], "min_start is DEAD, but max_start is not"),
    ([7, 1, 2, 3, 4, 5, 6, 0], "max_start is DEAD, but min_start is not"),
    ([7, 1, 3, 2, 4, 5, 6, 7], "min_match should not be greater than max_match"),
    ([7, 1, 2, 3, 5, 4, 6, 7], "min_accel should not be greater than max_accel"),
    ([7, 1, 2, 3, 4, 5, 7, 6], "min_start should not be greater than max_start"),
    ([7, 2, 2, 3, 4, 5, 6, 7], "quit_id should not be greater than min_match"),
    ([7, 4, 0, 0, 4, 5, 6, 7], "quit_id should not be greater than min_accel"),
    ([7, 6, 0, 0, 0, 0, 6, 7], "quit_id should not be greater than min_start"),
    ([7, 1, 4, 5, 2, 3, 6, 7], "min_match should not be greater than min_accel"),
    ([7, 1, 6, 7, 0, 0, 4, 5], "min_match should not be greater than min_start"),
    ([7, 1, 0, 0, 6, 7, 4, 5], "min_accel should not be greater than min_start"),
    ([0, 1, 2, 3, 4, 5, 6, 7], "quit_id should not be greater than max"),
    ([2, 1, 2, 3, 4, 5, 6, 7], "max_match should not be greater than max"),
    ([3, 1, 2, 3, 4, 5, 6, 7], "max_accel should not be greater than max"),
    ([5, 1, 2, 3, 4, 5, 6, 7], "max_start should not be greater than max")]
  for (l, msg) in cases do
    checkEq s!"Special.validate {msg}" (res (Special.fromBytes (encode l) 0)) s!"error {msg}"
  -- Premultiplied IDs, stride 4 (stride2 2): states 0..8 are 0, 4, ..., 28.
  let p := mk [28, 4, 8, 12, 16, 16, 20, 28]
  checkEq "validate_state_len ok" (res (p.validateStateLen 8 2)) "ok ()"
  checkEq "validate_state_len" (res (p.validateStateLen 7 2))
    "error max should not be greater than or equal to state length"
  let preds (id : Nat) := (p.isSpecialState (sid id), p.isDeadState (sid id), p.isQuitState (sid id),
    p.isMatchState (sid id), p.isAccelState (sid id), p.isStartState (sid id))
  checkEq "predicates" ([0, 4, 8, 12, 16, 20, 28, 32].map preds)
    [(true, true, false, false, false, false), (true, false, true, false, false, false),
     (true, false, false, true, false, false), (true, false, false, true, false, false),
     (true, false, false, false, true, false), (true, false, false, false, false, true),
     (true, false, false, false, false, true), (false, false, false, false, false, false)]
  checkEq "dead is not quit when quit is DEAD" ((mk []).isQuitState DEAD, (mk []).isMatchState DEAD)
    (false, false)
  checkEq "match_len" (p.matchLen 4, (mk []).matchLen 4) (2, 0)
  checkEq "matches, accels, starts" (p.matches, p.accels, p.starts, (mk []).starts)
    (true, true, true, false)

/-! ### `dfa/start.rs` and `Flags` -/

def flags (hasEmpty isUtf8 isAlwaysStartAnchored : Bool) : Flags :=
  { hasEmpty, isUtf8, isAlwaysStartAnchored }

def kindAndFlags : TestM Unit := do
  for (n, k) in [(0, StartKind.both), (1, .unanchored), (2, .anchored)] do
    checkEq s!"StartKind {n}" (res (StartKind.fromBytes (bytes (le32 n)) 0)) (res (.ok (k, 4) : Except DeserializeError _))
  checkEq "StartKind 3" (res (StartKind.fromBytes (bytes (le32 3)) 0)) "error unrecognized start kind"
  checkEq "StartKind short" (res (StartKind.fromBytes (bytes [0, 0, 0]) 0))
    "error buffer is too small to read start kind bytes"
  checkEq "StartKind has_*" ([StartKind.both, .unanchored, .anchored].map fun k => (k.hasUnanchored, k.hasAnchored))
    [(true, true), (true, false), (false, true)]
  for bits in [0:8] do
    checkEq s!"Flags {bits}" (res (Flags.fromBytes (bytes (le32 (bits + 0x100))) 0))
      (res (.ok (flags (bits &&& 1 != 0) (bits &&& 2 != 0) (bits &&& 4 != 0), 4) :
        Except DeserializeError (Flags × Nat)))
  checkEq "Flags short" (res (Flags.fromBytes (bytes [0, 0, 0]) 0))
    "error buffer is too small to read flag bitset"

/-! ### P15.3: sparse DFAs -/

open Leangrep.RegexAutomata.Dfa (StartError)
open Leangrep.RegexAutomata.Dfa.Sparse (DFA)
open Lean (Json)

def dfaFile (name : String) : IO ByteArray := IO.FS.readBinFile s!"testdata/dfa/{name}"

def unhex (s : String) : ByteArray :=
  let d (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  ⟨(Array.range (cs.size / 2)).map fun i => (d cs[2 * i]! * 16 + d cs[2 * i + 1]!).toUInt8⟩

/-- What the oracle records of a read: the error's text, or the fields below. -/
def summary : Except DeserializeError (DFA × Nat) → String
  | .error e => s!"error {e}"
  | .ok (dfa, nread) =>
    let d := dfa.toDebug
    let univ (m : Anchored) := (dfa.universalStartState m).map (·.asUsize)
    let kind := match dfa.startKind with
      | .both => "both" | .unanchored => "unanchored" | .anchored => "anchored"
    s!"nread {nread} debug {d.utf8ByteSize} {Golden.fnv1a64 d.toUTF8} state_len {dfa.tt.stateLen} " ++
    s!"pattern_len {dfa.patternLen} {kind} alphabet {dfa.byteClasses.alphabetLen} " ++
    s!"flags {dfa.hasEmpty} {dfa.isUtf8} {dfa.isAlwaysStartAnchored} " ++
    s!"universal {univ .no} {univ .yes}"

/-- The same fields from a golden record. -/
def expectedSummary (j : Json) : Except String String := do
  if let .ok e := j.getObjValAs? String "error" then return s!"error {e}"
  let n (k : String) : Except String Nat := j.getObjValAs? Nat k
  let b (k : String) : Except String Bool := j.getObjValAs? Bool k
  let o (k : String) : Except String (Option Nat) := do
    let v ← j.getObjVal? k
    if v.isNull then pure none else some <$> v.getNat?
  let hash ← Golden.Text.fromJson? j "debug"
  let .hashed len h := hash | throw "debug stored verbatim"
  return s!"nread {← n "nread"} debug {len} {h} state_len {← n "state_len"} " ++
    s!"pattern_len {← n "pattern_len"} {← j.getObjValAs? String "start_kind"} " ++
    s!"alphabet {← n "alphabet_len"} " ++
    s!"flags {← b "has_empty"} {← b "is_utf8"} {← b "is_always_start_anchored"} " ++
    s!"universal {← o "universal_unanchored"} {← o "universal_anchored"}"

/-- Every record of `sparse-dfa.jsonl`: the read gives Rust's result. -/
def sparseGolden : TestM Unit := do
  let records ← Golden.load "sparse-dfa"
  let mut counts : Std.HashMap String Nat := {}
  for j in records do
    let r : Except String _ := do
      let kind ← j.getObjValAs? String "kind"
      let file ← j.getObjValAs? String "file"
      pure (kind, file, ← expectedSummary j)
    match r with
    | .error e => fail "sparse-dfa record" s!"{e}: {j.compress}"
    | .ok (kind, file, expected) =>
      let mut buf ← dfaFile file
      let mut name := s!"sparse-dfa {kind} {file}"
      if kind == "prefix" then
        let n := (j.getObjValAs? Nat "len").toOption.getD 0
        buf := buf.extract 0 n
        name := s!"{name} {n}"
      if kind == "corrupt" then
        let off := (j.getObjValAs? Nat "offset").toOption.getD 0
        let hex := (j.getObjValAs? String "bytes").toOption.getD ""
        let bs := unhex hex
        for i in [0:bs.size] do buf := buf.set! (off + i) bs[i]!
        name := s!"{name} {off} {hex}"
      if kind == "file" && !expected.startsWith "error" then
        checkEq s!"{name}: nread is the file's length"
          ((DFA.fromBytes buf).toOption.map (·.2)) (some buf.size)
      checkEq name (summary (DFA.fromBytes buf)) expected
      counts := counts.insert kind (counts.getD kind 0 + 1)
  checkEq "sparse-dfa record counts" (["file", "corrupt", "prefix"].map fun k => decide (counts.getD k 0 ≥ 4))
    [true, true, true]
  check "sparse-dfa: at least 12 corruptions" (counts.getD "corrupt" 0 ≥ 12)
  check "sparse-dfa: at least 200 prefixes" (counts.getD "prefix" 0 ≥ 200)

/-- The methods of the `Automaton` impl that are not searches, on the grapheme DFA (layout
in `scripts/sparse-dfa-corpus.py`: quit state 9, match states 18 to 5418, start 5441). -/
def sparseMethods : TestM Unit := do
  let buf ← dfaFile "grapheme_break_fwd.littleendian.dfa"
  let .ok (dfa, _) := DFA.fromBytes buf | fail "sparse methods" "grapheme file does not read"
  let start (c : Config) := match dfa.startState c with
    | .ok id => s!"ok {id.asUsize}" | .error e => s!"error {e}"
  checkEq "start_state anchored" (start (Config.new.setAnchored .yes)) "ok 5441"
  checkEq "start_state anchored after a byte"
    (start ((Config.new.setAnchored .yes).setLookBehind (some 0x61))) "ok 5441"
  checkEq "start_state unanchored" (start Config.new)
    "error error computing start state because unanchored searches are not supported or enabled"
  checkEq "start_state pattern 0" (start (Config.new.setAnchored (.pattern PatternID.ZERO)))
    ("error error computing start state because anchored searches for a specific pattern (0) " ++
     "are not supported or enabled")
  checkEq "kinds of 0, 9, 18, 5418, 5441"
    ([0, 9, 18, 5418, 5441].map fun n =>
      let id := sid n
      (dfa.isSpecialState id, dfa.isDeadState id, dfa.isQuitState id, dfa.isMatchState id,
       dfa.isStartState id, dfa.isAccelState id))
    [(true, true, false, false, false, false), (true, false, true, false, false, false),
     (true, false, false, true, false, false), (true, false, false, true, false, false),
     (false, false, false, false, false, false)]
  checkEq "next_state DEAD" (dfa.nextState DEAD 0x61) DEAD
  checkEq "next_eoi_state DEAD" (dfa.nextEoiState DEAD) DEAD
  -- From the start, `a` may still take a combining mark: no match until the end of input.
  let a := dfa.nextState (sid 5441) 0x61
  check "next_state start 'a' is not a match" (!dfa.isSpecialState a) s!"{a.asUsize}"
  check "next_eoi_state after 'a' is a match" (dfa.isMatchState (dfa.nextEoiState a))
  checkEq "next_state_unchecked" (dfa.nextStateUnchecked (sid 5441) 0x61) a
  checkEq "match_len, match_pattern" (dfa.matchLen (sid 18), dfa.matchPattern (sid 18) 0)
    (1, PatternID.ZERO)
  checkEq "accelerator" (dfa.accelerator (sid 5441)).size 0
  checkEq "starts_for_each_pattern, memory_usage" (dfa.startsForEachPattern, dfa.memoryUsage)
    (false, 21716 + 48)
  -- A quit byte makes the start state an error.
  let quit := buf.set! 22388 1
  match DFA.fromBytes quit with
  | .error e => fail "quit set" s!"{e}"
  | .ok (q, _) =>
    checkEq "start_state after a quit byte"
      (match q.startState ((Config.new.setAnchored .yes).setLookBehind (some 0)) with
       | .ok id => s!"ok {id.asUsize}" | .error e => s!"error {e}")
      "error error computing start state because the look-behind byte \\x00 triggered a quit state"
  checkEq "StartError text" (toString (StartError.unsupportedAnchored .yes))
    "error computing start state because anchored searches are not supported or enabled"

open Leangrep.RegexAutomata.Dfa (Automaton)
open Leangrep.RegexAutomata.Dfa.Accel (findFwd findRev)
open Leangrep.RegexAutomata.Dfa.Automaton (trySearchFwd trySearchRev)

/-- A search result as the golden file writes it. -/
def searchResult : Except Leangrep.RegexAutomata.MatchError (Option Leangrep.RegexAutomata.HalfMatch) → String
  | .ok none => "null"
  | .ok (some hm) => s!"match {hm.pattern.asUsize} {hm.offset}"
  | .error e => s!"error {e}"

/-- The same from a golden record. -/
def expectedSearch (j : Json) : Except String String := do
  if let .ok e := j.getObjValAs? String "error" then return s!"error {e}"
  let m ← j.getObjVal? "match"
  if m.isNull then return "null"
  let #[p, o] ← m.getArr? | throw "bad match"
  return s!"match {← p.getNat?} {← o.getNat?}"

/-- Every record of `dfa-search.jsonl`: the search gives Rust's result. -/
def searchGolden : TestM Unit := do
  let records ← Golden.load "dfa-search"
  let mut dfas : Std.HashMap String DFA := {}
  let mut n := 0
  let mut unanchored := 0
  for j in records do
    let r : Except String _ := do
      pure (← j.getObjValAs? String "file", ← j.getObjValAs? String "dir",
        ← j.getObjValAs? String "anchored", ← j.getObjValAs? Bool "earliest",
        ← j.getObjValAs? Nat "start", ← j.getObjValAs? Nat "end",
        ← j.getObjValAs? String "haystack", ← expectedSearch j)
    let .ok (file, dir, anchored, earliest, start, «end», hex, expected) := r
      | fail "dfa-search record" j.compress
    let dfa ← match dfas[file]? with
      | some d => pure d
      | none =>
        let .ok (d, _) := DFA.fromBytes (← dfaFile file) | do
          fail "dfa-search" s!"{file} does not read"; continue
        dfas := dfas.insert file d
        pure d
    let input := (((Input.new (unhex hex)).setRange start «end»).setAnchored
      (if anchored == "yes" then .yes else .no)).setEarliest earliest
    let got := if dir == "fwd" then trySearchFwd dfa input else trySearchRev dfa input
    checkEq s!"dfa-search {file} {dir} {anchored} {earliest} {start}..{«end»} {hex}"
      (searchResult got) expected
    n := n + 1
    if anchored == "no" then unanchored := unanchored + 1
  check s!"dfa-search: at least 600 searches ({n})" (n ≥ 600)
  check s!"dfa-search: unanchored searches ({unanchored})" (unanchored ≥ 3)

/-- The accelerator searches (`dfa/accel.rs`), and a start state's quit error. -/
def accelAndQuit : TestM Unit := do
  let hay := "abcabc".toUTF8
  checkEq "accel find_fwd" ([bytes [0x63], bytes [0x63, 0x62], bytes [0x7A, 0x79, 0x63]].map
    (findFwd · hay 3)) [some 5, some 4, some 5]
  checkEq "accel find_fwd none" (findFwd (bytes [0x7A]) hay 0) none
  checkEq "accel find_rev" ([bytes [0x61], bytes [0x63, 0x62], bytes [0x7A, 0x79, 0x61]].map
    (findRev · hay 3)) [some 0, some 2, some 0]
  checkEq "accel find_rev none" (findRev (bytes [0x61]) hay 0) none
  let buf ← dfaFile "grapheme_break_fwd.littleendian.dfa"
  match DFA.fromBytes (buf.set! 22388 1) with
  | .error e => fail "quit set" s!"{e}"
  | .ok (q, _) =>
    let input := ((Input.new (bytes [0x61, 0, 0x62])).setRange 2).setAnchored .yes
    checkEq "try_search_fwd after a quit byte"
      (searchResult (trySearchFwd q input))
      "error quit search after observing byte \\x00 at offset 1"
    checkEq "try_search_fwd, quit byte not looked behind"
      (searchResult (trySearchFwd q (input.setRange 0))) "match 0 1"

/-! ### P16.1: dense DFAs -/

section Dense
open Leangrep.RegexAutomata.Dfa.Dense (Builder)
open Leangrep.RegexAutomata.Dfa
open Leangrep.RegexAutomata.Util.Alphabet (ByteSet)
open Leangrep.RegexAutomata (SyntaxConfig)
open Leangrep.RegexAutomata.Nfa.Thompson (WhichCaptures)
open Lean (Json)

/-- The builder a corpus line's options describe, as the oracle's `dense_dfa` sets it up. -/
def denseBuilder (opts : String) : Except String Builder := do
  let mut cfg : Leangrep.RegexAutomata.Dfa.Dense.Config := { accelerate := some false }
  let mut syn : SyntaxConfig := {}
  let mut th : Leangrep.RegexAutomata.Nfa.Thompson.Config := {}
  for o in (opts.splitOn ",").filter (· != "-") do
    let (k, v) := match o.splitOn "=" with
      | [k, v] => (k, v)
      | _ => (o, "")
    match k with
    | "minimize" => cfg := { cfg with minimize := some true }
    | "accelerate" => cfg := { cfg with accelerate := some true }
    | "anchored" => cfg := { cfg with startKind := some .anchored }
    | "unanchored" => cfg := { cfg with startKind := some .unanchored }
    | "both" => cfg := { cfg with startKind := some .both }
    | "all" => cfg := { cfg with matchKind := some .all }
    | "each" => cfg := { cfg with startsForEachPattern := some true }
    | "noclasses" => cfg := { cfg with byteClasses := some false }
    | "uwb" => cfg := { cfg with unicodeWordBoundary := some true }
    | "specialize" => cfg := { cfg with specializeStartStates := some true }
    | "quit" =>
      cfg := { cfg with quitset := some ((cfg.quitset.getD ByteSet.empty).add v.toNat!.toUInt8) }
    | "dfa-size" => cfg := { cfg with dfaSizeLimit := some (some v.toNat!) }
    | "det-size" => cfg := { cfg with determinizeSizeLimit := some (some v.toNat!) }
    | "reverse" => th := { th with reverse := some true }
    | "lineterm" =>
      syn := { syn with lineTerminator := v.toNat!.toUInt8 }
      th := { th with lookMatcher := some (({} : LookMatcher).setLineTerminator v.toNat!.toUInt8) }
    | "utf8" =>
      syn := { syn with utf8 := false }
      th := { th with utf8 := some false }
    | _ => throw s!"unknown option {o}"
  return ((Builder.new.configure cfg).syntax syn).thompson' th

/-- A built Dense.DFA as the oracle records it: its `{:#?}` form and state length, or the error. -/
def denseOutcome : Except Leangrep.RegexAutomata.Dfa.Dense.BuildError Dense.DFA → String × Option Nat
  | .ok dfa => (dfa.toDebug (alternate := true), some dfa.stateLen)
  | .error e => (s!"error: {e}", none)

def denseGolden : TestM Unit := do
  let records ← Golden.load "dfa"
  check "dfa records" (records.size ≥ 100) s!"{records.size}"
  let mut agreed := 0
  let mut accelAgreed := 0
  let mut minAgreed := 0
  -- Lines (options without `minimize`, patterns) that agree minimized, and those that need to.
  let mut minimizedOk : Array (String × Array String) := #[]
  let mut needMinimized : Array (String × Array String) := #[]
  -- What the agreeing accelerated lines cover: needle counts, and kinds of accelerated state.
  let mut accelKinds : Array String := #[]
  let mut limits : Array String := #[]
  let mut bytesAgreed := 0
  let mut builtCount := 0
  for j in records do
    let r : Except String _ := do
      let opts ← j.getObjValAs? String "options"
      let patterns ← j.getObjValAs? (Array String) "patterns"
      let expected ← match j.getObjValAs? String "error" with
        | .ok e => pure (Golden.Text.full s!"error: {e}", none)
        | .error _ => pure (← Golden.Text.fromJson? j "debug", some (← j.getObjValAs? Nat "state_len"))
      return (opts, patterns, expected, ← denseBuilder opts)
    match r with
    | .error e => fail "dfa record" s!"{e}: {j.compress}"
    | .ok (opts, patterns, (text, stateLen), builder) =>
      let built := builder.buildMany patterns
      if built.toBool then builtCount := builtCount + 1
      let (actual, actualLen) := denseOutcome built
      let name := s!"dfa {opts} {patterns}"
      let ok := text.matches actual && actualLen == stateLen
      check name ok s!"got {actualLen} {actual}\nexpected {stateLen} {repr text}"
      if let .ok dfa := built then
        let dense := dfa.toBytesLittleEndian
        let sparse := dfa.toSparse.toOption.map (·.toBytesLittleEndian)
        let hashed (b : ByteArray) := Golden.Text.hashed b.size (Golden.fnv1a64 b)
        let actualBytes := (hashed dense, sparse.map hashed)
        match (do pure (← Golden.Text.fromJson? j "dense", ← Golden.Text.fromJson? j "sparse") :
            Except String _) with
        | .ok (d, s) =>
          let ok := actualBytes == (d, some s)
          check s!"{name}: dense and sparse bytes" ok s!"got {repr actualBytes}"
          if ok then bytesAgreed := bytesAgreed + 1
        | .error e => fail s!"{name}: bytes record" e
        let valid := (dfa.special.validate : Except DeserializeError PUnit.{1}).toBool &&
          (dfa.special.validateStateLen dfa.stateLen dfa.stride2 :
            Except DeserializeError PUnit.{1}).toBool
        check s!"{name}: special ranges valid" valid
      let optList := opts.splitOn ","
      if ok && optList.contains "minimize" then
        minAgreed := minAgreed + 1
        let rest := optList.filter (· != "minimize")
        minimizedOk := minimizedOk.push (if rest.isEmpty then "-" else ",".intercalate rest, patterns)
      if !optList.contains "minimize" && !optList.contains "accelerate" then
        if let .ok dfa := built then
          if dfa.special.«matches» then needMinimized := needMinimized.push (opts, patterns)
      if ok && !(opts.splitOn ",").contains "accelerate" then agreed := agreed + 1
      if ok && (opts.splitOn ",").contains "accelerate" then
        accelAgreed := accelAgreed + 1
        if let .ok dfa := built then
          let starts := dfa.starts.map (·.1)
          let accelerated := dfa.states.filter (dfa.isAccelState ·.id)
          if accelerated.isEmpty then accelKinds := accelKinds.push "none"
          for st in accelerated do
            accelKinds := accelKinds.push s!"needles {(dfa.accelerator st.id).size}"
            if dfa.isMatchState st.id then accelKinds := accelKinds.push "match"
            else if starts.contains st.id then accelKinds := accelKinds.push "start"
            else accelKinds := accelKinds.push "normal"
          check s!"{name}: one accelerator per accelerated state"
            (dfa.accels.len == accelerated.size) s!"{dfa.accels.len} {accelerated.size}"
      if ok && ((opts.splitOn "-size").length > 1) then
        limits := limits.push s!"{(opts.splitOn "=")[0]!} {if stateLen.isNone then "fails" else "builds"}"
  check "every built line's serialisations agree" (bytesAgreed == builtCount && builtCount ≥ 300)
    s!"{bytesAgreed} of {builtCount}"
  check "at least 80 lines without acceleration agree" (agreed ≥ 80) s!"{agreed}"
  check "at least 30 lines with acceleration agree" (accelAgreed ≥ 30) s!"{accelAgreed}"
  check "at least 40 lines with minimize agree" (minAgreed ≥ 40) s!"{minAgreed}"
  check "lines with a match state checked minimized" (needMinimized.size ≥ 80) s!"{needMinimized.size}"
  for k in needMinimized do
    check s!"minimized twin agrees: {k.1} {k.2}" (minimizedOk.contains k)
  for k in ["none", "needles 1", "needles 2", "needles 3", "match", "start", "normal"] do
    check s!"accelerated lines cover: {k}" (accelKinds.contains k)
  for l in ["dfa-size fails", "dfa-size builds", "det-size fails", "det-size builds"] do
    check s!"two size-limit lines: {l}" ((limits.filter (· == l)).size ≥ 2) s!"{limits}"

def denseTests : TestM Unit := do
  -- `errors_with_unicode_word_boundary`
  check "errors_with_unicode_word_boundary" (Builder.new.build "\\b").toBool.not
  -- The doc examples of `always_match` and `never_match`.
  let search (d : Except _ Dense.DFA) (hay : String) := match d with
    | .ok d => searchResult (trySearchFwd d (Input.new hay.toUTF8))
    | .error e => s!"build error {e}"
  checkEq "always_match doc" ([search (Dense.DFA.alwaysMatch ()) "", search (Dense.DFA.alwaysMatch ()) "foo"])
    ["match 0 0", "match 0 0"]
  checkEq "never_match doc" ([search (Dense.DFA.neverMatch ()) "", search (Dense.DFA.neverMatch ()) "foo"])
    ["null", "null"]
  -- `quit_fwd` of `tests/dfa/api.rs` (its first assertion; the second is an overlapping search).
  let quitX : Leangrep.RegexAutomata.Dfa.Dense.Config :=
    { quitset := some (ByteSet.empty.add 'x'.toUInt8) }
  let searchWith (d : Except Leangrep.RegexAutomata.Dfa.Dense.BuildError Dense.DFA)
      (f : Dense.DFA → Except Leangrep.RegexAutomata.MatchError (Option Leangrep.RegexAutomata.HalfMatch)) :=
    match d with
    | .ok d => searchResult (f d)
    | .error e => s!"build error {e}"
  let abcxyz := Input.new "abcxyz".toUTF8
  checkEq "quit_fwd" (searchWith ((Builder.new.configure quitX).build "[[:word:]]+$")
    (trySearchFwd · abcxyz)) (searchResult (.error (.new (.quit 0x78 3))))
  -- `quit_rev`
  checkEq "quit_rev" (searchWith (((Builder.new.configure quitX).thompson' { reverse := some true }).build
      "^[[:word:]]+") (trySearchRev · abcxyz)) (searchResult (.error (.new (.quit 0x78 3))))
  -- `unicode_word_implicitly_works`
  let allHigh := (List.range 128).foldl (fun s b => s.add (b + 0x80).toUInt8) ByteSet.empty
  checkEq "unicode_word_implicitly_works"
    (searchWith ((Builder.new.configure { quitset := some allHigh }).build "\\b")
      (trySearchFwd · (Input.new " a".toUTF8))) "match 0 1"
  -- `heuristic_unicode_reverse` of `dense.rs`
  let heur := (Builder.new.configure { unicodeWordBoundary := some true }).thompson'
    { reverse := some true } |>.build "\\b[0-9]+\\b"
  checkEq "heuristic_unicode_reverse 1"
    (searchWith heur (trySearchRev · ((Input.new "β123".toUTF8).setRange 2)))
    (searchResult (.error (.new (.quit 0xB2 1))))
  checkEq "heuristic_unicode_reverse 2"
    (searchWith heur (trySearchRev · ((Input.new "123β".toUTF8).setRange 0 3)))
    (searchResult (.error (.new (.quit 0xCE 3))))
  -- Acceleration on a search: `a[^b]*b` jumps from `a` to the next `b`.
  checkEq "accelerated search" (searchWith (Dense.DFA.new "a[^b]*b")
    (trySearchFwd · (Input.new "xxaxxxxxxxxbxx".toUTF8))) "match 0 12"
  -- `minimize_sets_correct_match_states` of `tests/dfa/regression.rs`
  let gcb := "(?x)
            (?:
                \\p{gcb=Prepend}*
                (?:
                    (?:
                        (?:
                            \\p{gcb=L}*
                            (?:\\p{gcb=V}+|\\p{gcb=LV}\\p{gcb=V}*|\\p{gcb=LVT})
                            \\p{gcb=T}*
                        )
                        |
                        \\p{gcb=L}+
                        |
                        \\p{gcb=T}+
                    )
                    |
                    \\p{Extended_Pictographic}
                    (?:\\p{gcb=Extend}*\\p{gcb=ZWJ}\\p{Extended_Pictographic})*
                    |
                    [^\\p{gcb=Control}\\p{gcb=CR}\\p{gcb=LF}]
                )
                [\\p{gcb=Extend}\\p{gcb=ZWJ}\\p{gcb=SpacingMark}]*
            )
        "
  checkEq "minimize_sets_correct_match_states"
    (searchWith ((Builder.new.configure { startKind := some .anchored, minimize := some true }).build gcb)
      (trySearchFwd · ((Input.new (bytes [0xE2])).setAnchored .yes))) "null"

/-! ### P16.4: serialisation and the sparse conversion -/

/-- Three DFAs built as bstr built its files (`minimize`, anchored starts, every other option
at its default), equal to them byte for byte. -/
def bstrFiles : TestM Unit := do
  let anchoredMin : Leangrep.RegexAutomata.Dfa.Dense.Config :=
    { minimize := some true, startKind := some .anchored }
  for (file, pattern, reverse) in [("whitespace_anchored_fwd", "\\s+", false),
      ("whitespace_anchored_rev", "\\s+", true),
      ("regional_indicator_rev", "\\p{gcb=Regional_Indicator}", true)] do
    let expected ← dfaFile s!"{file}.littleendian.dfa"
    match ((Builder.new.configure anchoredMin).thompson' { reverse := some reverse }).build pattern with
    | .error e => fail s!"bstr {file}" s!"build error {e}"
    | .ok dfa =>
      let got := dfa.toBytesLittleEndian
      check s!"bstr {file}: byte for byte ({expected.size} bytes)" (got == expected)
        s!"got {got.size} bytes"

/-- P12R.3: a reverse search over a logical window (`Input.haystackStart = L`) finds what the
same search over the copied slice `haystack[L:]` finds, shifted by `L`. -/
def reverseWindow : TestM Unit := do
  let rev := fun (pat : String) =>
    (Builder.new.thompson' { reverse := some true }).build pat
  let shift (L : Nat) : Except Leangrep.RegexAutomata.MatchError (Option Leangrep.RegexAutomata.HalfMatch) →
      String
    | .ok (some hm) => s!"match {hm.pattern.asUsize} {hm.offset + L}"
    | r => searchResult r
  let window (L s e : Nat) (h : ByteArray) : Input :=
    { (Input.new h).setRange s e with haystackStart := L }
  -- The done-when cases: `\Aabc` on `xabc`, search start 1.
  match rev "\\Aabc" with
  | .error e => fail "reverseWindow" s!"build error {e}"
  | .ok d =>
    let h := "xabc".toUTF8
    checkEq "rev \\Aabc, logical start 1" (searchResult (trySearchRev d (window 1 1 4 h)))
      "match 0 1"
    checkEq "rev \\Aabc, copied slice" (searchResult (trySearchRev d ((Input.new "abc".toUTF8))))
      "match 0 0"
    checkEq "rev \\Aabc, logical start 0" (searchResult (trySearchRev d (window 0 1 4 h))) "null"
  -- Exhaustive: every window of a few haystacks, dense and sparse, including word boundaries
  -- and `x[^q]*` shapes the reverse accelerator jumps over.
  let mut n := 0
  for pat in ["\\Aab", "^ab", "ab", "(?-u)\\bab", "(?-u)\\Bb", "a[^q]*b", "(?-u)b?\\b", "(?m)^b", "q|a", "$"] do
    let .ok d := rev pat | do fail "reverseWindow" s!"build {pat}"; continue
    let .ok sp := d.toSparse | do fail "reverseWindow" s!"sparse {pat}"; continue
    for hs in ["", "ab", "xabab", "ab\nab", "zzqabzzab", "aqqqb"] do
      let h := hs.toUTF8
      for L in [0:h.size + 1] do
        for s in [L:h.size + 1] do
          for e in [s:h.size + 1] do
            let copy := Input.new (h.extract L h.size) |>.setRange (s - L) (e - L)
            let w := window L s e h
            checkEq s!"rev dense {pat} {hs.quote} L={L} {s}..{e}"
              (searchResult (trySearchRev d w)) (shift L (trySearchRev d copy))
            checkEq s!"rev sparse {pat} {hs.quote} L={L} {s}..{e}"
              (searchResult (trySearchRev sp w)) (shift L (trySearchRev sp copy))
            n := n + 1
  check s!"reverseWindow: windows searched ({n})" (n ≥ 1000)

def sparseTests : TestM Unit := do
  let searchWith (d : Except Leangrep.RegexAutomata.Dfa.Dense.BuildError Sparse.DFA)
      (f : Sparse.DFA → Except Leangrep.RegexAutomata.MatchError (Option Leangrep.RegexAutomata.HalfMatch)) :=
    match d with
    | .ok d => searchResult (f d)
    | .error e => s!"build error {e}"
  -- `heuristic_unicode_forward` and `heuristic_unicode_reverse` of `sparse.rs`: both build
  -- the reverse DFA, as Rust's do.
  let heur := ((Builder.new.configure { unicodeWordBoundary := some true }).thompson'
    { reverse := some true } |>.build "\\b[0-9]+\\b") >>= (·.toSparse)
  let quitB2 := searchResult (.error (.new (.quit 0xB2 1)))
  let quitCE := searchResult (.error (.new (.quit 0xCE 3)))
  let beta123 := (Input.new "β123".toUTF8).setRange 2
  let n123beta := (Input.new "123β".toUTF8).setRange 0 3
  checkEq "heuristic_unicode_forward"
    [searchWith heur (trySearchFwd · beta123), searchWith heur (trySearchFwd · n123beta)]
    [quitB2, quitCE]
  checkEq "heuristic_unicode_reverse"
    [searchWith heur (trySearchRev · beta123), searchWith heur (trySearchRev · n123beta)]
    [quitB2, quitCE]
  -- `regression_start_state_not_match` of `sparse.rs`: every start ID set to the first
  -- match state; reading the bytes back fails.
  match Dense.DFA.new "abc" >>= (·.toSparse) with
  | .error e => fail "regression_start_state_not_match" s!"build error {e}"
  | .ok dfa =>
    let mut table := dfa.st.table
    for i in [0:table.size / 4] do
      table := (writeStateId dfa.special.minMatch table (i * 4)).1
    let bad := { dfa with st := { dfa.st with table } }.toBytesLittleEndian
    check "regression_start_state_not_match" (Sparse.DFA.fromBytes bad).toBool.not
    -- A round trip: read back, the DFA writes the same bytes.
    let good := dfa.toBytesLittleEndian
    check "sparse round trip"
      ((Sparse.DFA.fromBytes good).toOption.map (·.1.toBytesLittleEndian) == some good)
  -- `universal_start_search` of `tests/dfa/api.rs`, on the dense DFA and its sparse form.
  let find {A} [Automaton A] (dfa : A) (haystack : ByteArray) : String := Id.run do
    let some start := Automaton.universalStartState dfa .no | return "no universal start"
    let mut state := start
    let mut lastMatch : Option (Nat × Nat) := none
    for i in [0:haystack.size] do
      let b := haystack[i]!
      state := Automaton.nextState dfa state b
      if Automaton.isSpecialState dfa state then
        if Automaton.isMatchState dfa state then
          lastMatch := some ((Automaton.matchPattern dfa state 0).asUsize, i)
        else if Automaton.isDeadState dfa state then
          return s!"{lastMatch}"
        else if Automaton.isQuitState dfa state then
          if lastMatch.isSome then return s!"{lastMatch}"
          return s!"quit {b} {i}"
    state := Automaton.nextEoiState dfa state
    if Automaton.isMatchState dfa state then
      lastMatch := some ((Automaton.matchPattern dfa state 0).asUsize, haystack.size)
    return s!"{lastMatch}"
  let hay := "123 foobar 4567"
  for (pats, from_, pat, off) in [(#["[a-z]+"], 0, 0, 10), (#["[0-9]{4}"], 0, 0, 15),
      (#["[a-z]+", "[0-9]+"], 0, 1, 3), (#["[a-z]+", "[0-9]+"], 3, 0, 7),
      (#["[a-z]+", "[0-9]+"], 10, 1, 5)] do
    let h := (hay.toUTF8.extract from_ hay.utf8ByteSize)
    let expected := s!"{some (pat, off)}"
    match Dense.DFA.newMany pats with
    | .error e => fail "universal_start_search" s!"build error {e}"
    | .ok dfa =>
      checkEq s!"universal_start_search dense {pats} {from_}" (find dfa h) expected
      match dfa.toSparse with
      | .error e => fail "universal_start_search" s!"to_sparse error {e}"
      | .ok sp => checkEq s!"universal_start_search sparse {pats} {from_}" (find sp h) expected

end Dense

def run : TestM Unit := do
  startTests
  startByteMapTests
  paddingTest
  readers
  headerReaders
  arithmetic
  specialTests
  kindAndFlags
  sparseGolden
  sparseMethods
  searchGolden
  accelAndQuit
  denseGolden
  denseTests
  bstrFiles
  reverseWindow
  sparseTests

end Tests.AutomataDfa

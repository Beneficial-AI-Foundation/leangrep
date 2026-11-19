import Leangrep.RegexAutomata.Util.Start
import Leangrep.RegexAutomata.Dfa.Special
import Leangrep.RegexAutomata.Dfa.Start
import Leangrep.RegexAutomata.Dfa.Dense
import Tests.Harness

/-!
Suite `automata-dfa` (PLAN.md P15.2): the four tests of
`regex-automata-0.4.15/src/util/start.rs` and `padding` of `util/wire.rs`, ported; every wire
reader on an accepted buffer and on one a byte too short; `Special.fromBytes` on a valid
layout and on one layout per error branch of `validate`; `StartByteMap`, `StartKind` and
`Flags`. Error texts are Rust's `Display` strings, read off `wire.rs` and `special.rs`.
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

def run : TestM Unit := do
  startTests
  startByteMapTests
  paddingTest
  readers
  headerReaders
  arithmetic
  specialTests
  kindAndFlags

end Tests.AutomataDfa

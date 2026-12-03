import CODE.Leangrep.Bstr.Unicode.Grapheme
import Tests.Harness
import Tests.Golden

/-!
Suite `bstr-grapheme` (PLAN.md P15.5): `graphemeIndices` against
`testdata/golden/graphemes.jsonl`, which `tools/oracle graphemes` writes from
`bstr::ByteSlice::grapheme_indices` (TESTING.md section 3); the embedded DFA against the file
in `testdata/dfa/`; and the two facts `Grapheme.lean`'s header relies on: every anchored start
state is the same state, and the DFA has no quit byte. Prints the time of the DFA's first use.
-/
namespace Tests.BstrGrapheme
open Tests
open Lean (Json)
open Leangrep.Bstr.Unicode.Grapheme (graphemeIndices decodeGrapheme)
open Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd (GRAPHEME_BREAK_FWD)

def unhex (s : String) : ByteArray :=
  Leangrep.Bstr.Unicode.Fsm.GraphemeBreakFwd.unhex s

def run : TestM Unit := do
  -- First use: hex decoding, reading and validating the DFA.
  let t0 ← IO.monoNanosNow
  let r := GRAPHEME_BREAK_FWD.get
  let ok := match r with | .ok _ => true | .error _ => false
  let t1 ← IO.monoNanosNow
  IO.println s!"bstr-grapheme: first use of the DFA took {(t1 - t0) / 1000} µs"
  check "DFA reads" ok
  let .ok dfa := r | return
  let file ← IO.FS.readBinFile "testdata/dfa/grapheme_break_fwd.littleendian.dfa"
  check "embedded bytes are the file" <|
    unhex (include_str "../CODE/Leangrep/Bstr/Unicode/Fsm/grapheme_break_fwd.littleendian.hex")
      == file
  let starts := dfa.st.iter.filter (·.2.1 == .yes) |>.map (·.1)
  check s!"anchored start states all equal ({starts.size})"
    (starts.size == 6 && starts.all (· == starts[0]!))
  check "no quit byte" ((List.range 256).all fun b => !dfa.quitset.contains b.toUInt8)

  checkEq "empty" (graphemeIndices ByteArray.empty) #[]
  checkEq "decode at end" (decodeGrapheme "ab".toUTF8 2) 0
  -- D-024: bstr's DFA has no GB9c.
  checkEq "क्ष splits" (graphemeIndices "क्ष".toUTF8) #[(0, 6), (6, 9)]

  let mut n := 0
  for j in ← Golden.load "graphemes" do
    let r : Except String (String × Array Nat) := do
      pure (← j.getObjValAs? String "haystack", ← j.getObjValAs? (Array Nat) "ends")
    let .ok (hex, ends) := r | fail "graphemes record" j.compress
    checkEq s!"graphemes {hex}" ((graphemeIndices (unhex hex)).map (·.2)) ends
    n := n + 1
  check s!"graphemes: at least 500 haystacks ({n})" (n ≥ 500)

end Tests.BstrGrapheme

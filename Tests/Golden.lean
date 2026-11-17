import Lean.Data.Json

/-!
Reading the golden data in `testdata/golden/`, which `tools/oracle` produces from the
reference crates (TESTING.md section 3). Each file is JSON lines: one record per line.
-/
namespace Tests.Golden
open Lean (Json)

def dir : System.FilePath := "testdata/golden"

/-- Every record of `testdata/golden/<name>.jsonl`. A line that does not parse is an error
naming the file and line. -/
def load (name : String) : IO (Array Json) := do
  let path := dir / s!"{name}.jsonl"
  let mut out := #[]
  let mut n := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    n := n + 1
    if line.isEmpty then continue
    match Json.parse line with
    | .ok j => out := out.push j
    | .error e => throw <| IO.userError s!"{path}:{n}: {e}"
  return out

/-- FNV-1a, 64 bits: how the oracle stores a string too long to keep verbatim. -/
def fnv1a64 (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- A string as the oracle stores it: verbatim, or as UTF-8 length and `fnv1a64` hash. -/
inductive Text where
  | full (s : String)
  | hashed (len : Nat) (hash : UInt64)
  deriving BEq, Repr

/-- Whether `s` is the stored string. -/
def Text.matches : Text → String → Bool
  | .full e, s => e == s
  | .hashed n h, s => s.utf8ByteSize == n && fnv1a64 s.toUTF8 == h

/-- Read a `Text` from the fields `key` (verbatim) or `key_len` and `key_hash` (16 hex
digits). -/
def Text.fromJson? (j : Json) (key : String) : Except String Text :=
  match j.getObjValAs? String key with
  | .ok s => pure (.full s)
  | .error _ => do
    let hex ← j.getObjValAs? String s!"{key}_hash"
    let hash ← hex.toList.foldlM (init := (0 : UInt64)) fun h c =>
      if c.isDigit then pure (h * 16 + (c.toNat - '0'.toNat).toUInt64)
      else if 'a' ≤ c && c ≤ 'f' then pure (h * 16 + (c.toNat - 'a'.toNat + 10).toUInt64)
      else throw s!"bad hex digit in {key}_hash: {hex}"
    return .hashed (← j.getObjValAs? Nat s!"{key}_len") hash

end Tests.Golden

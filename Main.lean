import Leangrep

/-! The `leangrep` executable: ripgrep's `main` (`Leangrep/Core/Main.lean`). -/

def main (argv : List String) : IO UInt32 := Leangrep.Core.main argv

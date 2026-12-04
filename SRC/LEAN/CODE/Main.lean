import CODE.Leangrep

/-! The `leangrep` executable: ripgrep's `main` (`Leangrep/Core/Main.lean`). The arguments come
from `Os.IO.argsOs`, which has their bytes (D-028, A-18); `main`'s own list has U+FFFD in place
of any byte that is not UTF-8. -/

def main (argv : List String) : IO UInt32 := do
  Leangrep.Core.main (← Leangrep.Os.IO.argsOs argv)

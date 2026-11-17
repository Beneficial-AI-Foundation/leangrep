import Leangrep

/-- STUB (listed in PROGRESS.md): prints an error and exits with rg's error
code 2, so every differential test fails until the CLI exists (PLAN.md P10). -/
def main (_args : List String) : IO UInt32 := do
  IO.eprintln "leangrep: not implemented"
  return 2

/-!
Minimal test harness for the `leangrep_test` driver (`lake test`).

A suite is a `TestM Unit` that calls `check` / `checkEq` / `skip`. Failures are
printed as they happen; `runSuites` prints one summary line per suite.
-/
namespace Tests

structure Counts where
  passed : Nat := 0
  failed : Nat := 0
  skipped : Nat := 0

abbrev TestM := StateT Counts IO

def pass : TestM Unit :=
  modify fun c => { c with passed := c.passed + 1 }

def fail (name msg : String) : TestM Unit := do
  IO.eprintln s!"FAIL {name}: {msg}"
  modify fun c => { c with failed := c.failed + 1 }

/-- Record `n` tests as not run. A skip is never a pass: PLAN.md "done when"
lines state how many skips a task may leave behind. -/
def skip (n : Nat := 1) : TestM Unit :=
  modify fun c => { c with skipped := c.skipped + n }

def check (name : String) (ok : Bool) (msg : String := "") : TestM Unit :=
  if ok then pass else fail name msg

def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  if actual == expected then pass
  else fail name s!"expected {repr expected}, got {repr actual}"

/-- Fixed-seed pseudo-random generator for property tests (SplitMix64), so every run sees
the same inputs. Thread it through a test with `let (x, g) := g.below n`. -/
structure Rng where
  state : UInt64 := 0x1EAF6E9

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A number in `[0, n)`, for `n > 0`. -/
def Rng.below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  (x.toNat % n, g)

/-- Run every suite whose name starts with one of `filters` (all suites when
`filters` is empty). Returns exit code 1 if any test failed, or if the filters
selected nothing. -/
def runSuites (suites : List (String × TestM Unit)) (filters : List String) : IO UInt32 := do
  let selected := suites.filter fun (name, _) =>
    filters.isEmpty || filters.any (·.isPrefixOf name)
  if selected.isEmpty then
    IO.eprintln s!"no test suite matches {filters}; suites: {suites.map (·.1)}"
    return 1
  let mut failed := false
  for (name, suite) in selected do
    let ((), c) ← suite.run {}
    IO.println s!"{name}: {c.passed} passed, {c.failed} failed, {c.skipped} skipped"
    if c.failed > 0 then failed := true
  return if failed then 1 else 0

end Tests

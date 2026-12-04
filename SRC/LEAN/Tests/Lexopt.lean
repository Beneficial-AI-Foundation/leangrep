import CODE.Leangrep.Lexopt
import Tests.Harness

/-!
Suite `lexopt` (PLAN.md P9.1): the tests of `lexopt-0.3.2/src/lib.rs` with Rust's names.
Ported: `test_basic`, `test_combined`, `test_long`, `test_dash_args`, `test_missing_value`,
`test_weird_args` (without its invalid-UTF-8 `--=@` block), `test_unicode`,
`short_opt_equals_sign`, `multi_values`, plus extras for `Arg.unexpected` and the error text.
Not ported: the tests that need invalid UTF-8 (D-008) and those of unported API (`raw_args`,
`bin_name`, `ValueExt`, `set_short_equals` tests, fuzzing).
-/
namespace Tests.Lexopt
open Leangrep.Lexopt

def parse (args : String) : Parser :=
  Parser.fromArgs ((args.splitOn " ").filter (· ≠ ""))

def show? (r : Except Error α) [Repr α] : String :=
  match r with
  | .ok a => reprStr a
  | .error e => s!"error: {e}"

/-- `assert_eq!(p.next()?, expected)`. -/
def nextIs (n : String) (p : Parser) (expected : Option Arg) : TestM Parser := do
  let (r, p) := p.next
  match r with
  | .ok a => checkEq n a expected
  | .error e => fail n s!"unexpected error {e}"
  pure p

/-- `assert_eq!(p.value()?, expected)`. -/
def valueIs (n : String) (p : Parser) (expected : String) : TestM Parser := do
  let (r, p) := p.value
  match r with
  | .ok v => checkEq n v expected
  | .error e => fail n s!"unexpected error {e}"
  pure p

/-- `assert_eq!(p.next().unwrap_err().to_string(), msg)`. -/
def nextErr (n : String) (p : Parser) (msg : String) : TestM Parser := do
  let (r, p) := p.next
  match r with
  | .error e => checkEq n (toString e) msg
  | .ok a => fail n s!"expected error, got {repr a}"
  pure p

def valueErr (n : String) (p : Parser) (msg : String) : TestM Parser := do
  let (r, p) := p.value
  match r with
  | .error e => checkEq n (toString e) msg
  | .ok v => fail n s!"expected error, got {v}"
  pure p

def test_basic : TestM Unit := do
  let n := "test_basic"
  let p := parse "-n 10 foo - -- baz -qux"
  let p ← nextIs n p (some (.short 'n'))
  let p ← valueIs n p "10"
  let p ← nextIs n p (some (.value "foo"))
  let p ← nextIs n p (some (.value "-"))
  let p ← nextIs n p (some (.value "baz"))
  let p ← nextIs n p (some (.value "-qux"))
  let p ← nextIs n p none
  let p ← nextIs n p none
  let _ ← nextIs n p none

def test_combined : TestM Unit := do
  let n := "test_combined"
  let p := parse "-abc -fvalue -xfvalue"
  let p ← nextIs n p (some (.short 'a'))
  let p ← nextIs n p (some (.short 'b'))
  let p ← nextIs n p (some (.short 'c'))
  let p ← nextIs n p (some (.short 'f'))
  let p ← valueIs n p "value"
  let p ← nextIs n p (some (.short 'x'))
  let p ← nextIs n p (some (.short 'f'))
  let p ← valueIs n p "value"
  let _ ← nextIs n p none

def test_long : TestM Unit := do
  let n := "test_long"
  let p := parse "--foo --bar=qux --foobar=qux=baz"
  let p ← nextIs n p (some (.long "foo"))
  let p ← nextIs n p (some (.long "bar"))
  let p ← valueIs n p "qux"
  let p ← nextIs n p (some (.long "foobar"))
  let p ← nextErr n p "unexpected argument for option '--foobar': \"qux=baz\""
  let _ ← nextIs n p none

def test_dash_args : TestM Unit := do
  let n := "test_dash_args"
  -- "--" should indicate the end of the options
  let p := parse "-x -- -y"
  let p ← nextIs n p (some (.short 'x'))
  let p ← nextIs n p (some (.value "-y"))
  let _ ← nextIs n p none
  -- ...unless it's an argument of an option
  let p := parse "-x -- -y"
  let p ← nextIs n p (some (.short 'x'))
  let p ← valueIs n p "--"
  let p ← nextIs n p (some (.short 'y'))
  let _ ← nextIs n p none
  -- "-" is a valid value that should not be treated as an option
  let p := parse "-x - -y"
  let p ← nextIs n p (some (.short 'x'))
  let p ← nextIs n p (some (.value "-"))
  let p ← nextIs n p (some (.short 'y'))
  let _ ← nextIs n p none
  -- '-' as a short option in this position
  let p := parse "-x-y"
  let p ← nextIs n p (some (.short 'x'))
  let p ← nextIs n p (some (.short '-'))
  let p ← nextIs n p (some (.short 'y'))
  let _ ← nextIs n p none

def test_missing_value : TestM Unit := do
  let n := "test_missing_value"
  let p := parse "-o"
  let p ← nextIs n p (some (.short 'o'))
  let _ ← valueErr n p "missing argument for option '-o'"
  let q := parse "--out"
  let q ← nextIs n q (some (.long "out"))
  let _ ← valueErr n q "missing argument for option '--out'"
  let r := parse ""
  let _ ← valueErr n r "missing argument"

def test_weird_args : TestM Unit := do
  let n := "test_weird_args"
  let p := Parser.fromArgs ["", "--=", "--=3", "-", "-x", "--", "-", "-x", "--", "", "-", "-x"]
  let p ← nextIs n p (some (.value ""))
  let p ← nextIs n p (some (.long ""))
  let p ← valueIs n p ""
  let p ← nextIs n p (some (.long ""))
  let p ← valueIs n p "3"
  let p ← nextIs n p (some (.value "-"))
  let p ← nextIs n p (some (.short 'x'))
  let p ← valueIs n p "--"
  let p ← nextIs n p (some (.value "-"))
  let p ← nextIs n p (some (.short 'x'))
  let p ← nextIs n p (some (.value ""))
  let p ← nextIs n p (some (.value "-"))
  let p ← nextIs n p (some (.value "-x"))
  let _ ← nextIs n p none
  -- The `--=@` block needs an invalid UTF-8 argument (D-008): not ported.
  let r := parse ""
  let _ ← nextIs n r none

def test_unicode : TestM Unit := do
  let n := "test_unicode"
  let p := parse "-aµ --µ=10 µ --foo=µ"
  let p ← nextIs n p (some (.short 'a'))
  let p ← nextIs n p (some (.short 'µ'))
  let p ← nextIs n p (some (.long "µ"))
  let p ← valueIs n p "10"
  let p ← nextIs n p (some (.value "µ"))
  let p ← nextIs n p (some (.long "foo"))
  let _ ← valueIs n p "µ"

def short_opt_equals_sign : TestM Unit := do
  let n := "short_opt_equals_sign"
  let p := parse "-a=b"
  let p ← nextIs n p (some (.short 'a'))
  let p ← valueIs n p "b"
  let _ ← nextIs n p none
  let p := parse "-a=b"
  let p ← nextIs n p (some (.short 'a'))
  let p ← nextErr n p "unexpected argument for option '-a': \"b\""
  let _ ← nextIs n p none
  let p := parse "-a="
  let p ← nextIs n p (some (.short 'a'))
  let p ← valueIs n p ""
  let _ ← nextIs n p none
  let p := parse "-a="
  let p ← nextIs n p (some (.short 'a'))
  let p ← nextErr n p "unexpected argument for option '-a': \"\""
  let _ ← nextIs n p none
  let p := parse "-="
  let p ← nextIs n p (some (.short '='))
  let _ ← nextIs n p none
  let p := parse "-=a"
  let p ← nextIs n p (some (.short '='))
  let _ ← valueIs n p "a"

/-- `p.next()?.unwrap()`: take the first argument, which must exist. -/
def first (n : String) (p : Parser) : TestM Parser := do
  let (r, p) := p.next
  match r with
  | .ok (some _) => pass
  | r => fail n s!"expected an argument, got {show? r}"
  pure p

/-- `p.values()?` then `iter.by_ref().collect()` and `iter.next().is_none()`. -/
def valuesAre (n : String) (p : Parser) (expected : Array String) : TestM Parser := do
  match p.values with
  | .error e => fail n s!"values: {e}"; pure p
  | .ok it =>
    let (vs, it, p) := it.collect p
    checkEq n vs expected
    let (v, _, p) := it.next p
    checkEq n v none
    pure p

def multi_values : TestM Unit := do
  let n := "multi_values"
  for case in ["-a b c d", "-ab c d", "-a b c d --", "--a b c d"] do
    let p ← first n (parse case)
    let p ← valuesAre s!"{n} {case}" p #["b", "c", "d"]
    let _ ← nextIs s!"{n} {case}" p none
  for case in ["-a=b c", "--a=b c"] do
    let p ← first n (parse case)
    let p ← valuesAre s!"{n} {case}" p #["b"]
    let p ← nextIs s!"{n} {case}" p (some (.value "c"))
    let _ ← nextIs s!"{n} {case}" p none
  for case in ["-a", "--a", "-a -b", "-a -- b", "-a --"] do
    let p ← first n (parse case)
    check s!"{n} {case}" (p.values matches .error _)
    let (r, p) := p.next
    check s!"{n} {case}" (r matches .ok _)
    let (r, _) := p.next
    check s!"{n} {case}" (r matches .ok none) s!"got {show? r}"
  for case in ["-a=", "--a="] do
    let p ← first n (parse case)
    let p ← valuesAre s!"{n} {case}" p #[""]
    let _ ← nextIs s!"{n} {case}" p none
  -- `.values()` does not eagerly consume the first value
  for case in ["-a=b", "--a=b", "-a b"] do
    let p ← first n (parse case)
    check s!"{n} {case}" (p.values matches .ok _)
    let _ ← valueIs s!"{n} {case}" p "b"
  let p ← first n (parse "-ab")
  check n (p.values matches .ok _)
  let _ ← nextIs n p (some (.short 'b'))

def extras : TestM Unit := do
  let n := "extras"
  checkEq n (toString (Arg.short 'x').unexpected) "invalid option '-x'"
  checkEq n (toString (Arg.long "foo").unexpected) "invalid option '--foo'"
  checkEq n (toString (Arg.value "a\"b\n").unexpected) "unexpected argument \"a\\\"b\\n\""
  -- rg's shape: a short flag that takes a value, attached or not.
  let p := parse "-A3 -B 2 -e=x"
  let p ← nextIs n p (some (.short 'A'))
  let p ← valueIs n p "3"
  let p ← nextIs n p (some (.short 'B'))
  let p ← valueIs n p "2"
  let p ← nextIs n p (some (.short 'e'))
  let p ← valueIs n p "x"
  let _ ← nextIs n p none
  -- With short equals off, `=` is kept in the value.
  let p := (parse "-e=x").setShortEquals false
  let p ← nextIs n p (some (.short 'e'))
  let _ ← valueIs n p "=x"
  -- After `--`, `values` takes arguments that look like options.
  let p := parse "-- a -b"
  let p ← nextIs n p (some (.value "a"))
  let p ← valuesAre n p #["-b"]
  let _ ← nextIs n p none

def run : TestM Unit := do
  test_basic
  test_combined
  test_long
  test_dash_args
  test_missing_value
  test_weird_args
  test_unicode
  short_opt_equals_sign
  multi_values
  extras

end Tests.Lexopt

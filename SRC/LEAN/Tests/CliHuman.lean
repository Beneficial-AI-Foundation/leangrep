import CODE.Leangrep.Cli.Human
import Tests.Harness

/-!
Suite `cli-human` (PLAN.md P11.5): the tests of `ripgrep/crates/cli/src/human.rs`, with Rust's
names, and two checks of the `u64` bounds that `Nat` does not have.
-/
namespace Tests.CliHuman
open Tests
open Leangrep.Cli (parseHumanReadableSize)

def ok (name s : String) (expected : Nat) : TestM Unit :=
  match parseHumanReadableSize s with
  | .ok x => checkEq name x expected
  | .error e => fail name s!"unexpected error: {e}"

def err (name s : String) : TestM Unit :=
  check name (parseHumanReadableSize s matches .error _)

def run : TestM Unit := do
  ok "suffix_none" "123" 123
  ok "suffix_k" "123K" (123 * 2 ^ 10)
  ok "suffix_m" "123M" (123 * 2 ^ 20)
  ok "suffix_g" "123G" (123 * 2 ^ 30)
  err "invalid_empty" ""
  err "invalid_non_digit" "a"
  err "invalid_overflow" "9999999999999999G"
  err "invalid_suffix" "123T"
  -- The bounds: digits worth 2^64, a product worth 2^64; and the largest of each that fits.
  err "bound digits" "18446744073709551616"
  err "bound product" "18014398509481984K"
  ok "bound digits max" "18446744073709551615" (2 ^ 64 - 1)
  ok "bound product max" "18014398509481983K" (18014398509481983 * 2 ^ 10)

end Tests.CliHuman

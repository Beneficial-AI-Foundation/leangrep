import Leangrep.RegexAutomata.Util.Search

/-!
Port of `regex-automata-0.4.15/src/dfa/automaton.rs`. Started by P15.3 with `StartError`
(`:2092`) and `fmt_state_indicator` (`:2207`), because the sparse DFA's `start_state` and
`Debug` use them; the `Automaton` trait and the searches come with P15.4.

Deliberate differences from Rust: `fmtStateIndicator` takes the six predicates as a structure
of functions until the `Automaton` class exists (P15.4 makes it take the class).
-/

namespace Leangrep.RegexAutomata.Dfa

/-- An error from computing a start state. -/
inductive StartError where
  /-- The look-behind byte is a quit byte. -/
  | quit (byte : UInt8)
  /-- The DFA has no start states for this anchored mode. -/
  | unsupportedAnchored (mode : Anchored)
  deriving BEq, Repr, Inhabited

namespace StartError

/-- Rust's `Display for StartError`. -/
def toString : StartError → String
  | .quit byte =>
    s!"error computing start state because the look-behind byte {debugByte byte} " ++
    "triggered a quit state"
  | .unsupportedAnchored .yes =>
    "error computing start state because anchored searches are not supported or enabled"
  | .unsupportedAnchored .no =>
    "error computing start state because unanchored searches are not supported or enabled"
  | .unsupportedAnchored (.pattern pid) =>
    "error computing start state because anchored searches for a specific pattern " ++
    s!"({pid.asUsize}) are not supported or enabled"

end StartError

instance : ToString StartError := ⟨StartError.toString⟩

/-- The predicates `fmt_state_indicator` asks of a DFA. -/
structure StateKinds where
  isDead : StateID → Bool
  isQuit : StateID → Bool
  isStart : StateID → Bool
  isAccel : StateID → Bool
  isMatch : StateID → Bool

/-- `fmt_state_indicator`: two characters telling dead (`D`), quit (`Q`), start (`>`),
match (`*`) and accelerated (`A`) states apart. -/
def fmtStateIndicator (dfa : StateKinds) (id : StateID) : String :=
  if dfa.isDead id then if dfa.isStart id then "D>" else "D "
  else if dfa.isQuit id then "Q "
  else if dfa.isStart id then if dfa.isAccel id then "A>" else " >"
  else if dfa.isMatch id then if dfa.isAccel id then "A*" else " *"
  else if dfa.isAccel id then "A "
  else "  "

end Leangrep.RegexAutomata.Dfa

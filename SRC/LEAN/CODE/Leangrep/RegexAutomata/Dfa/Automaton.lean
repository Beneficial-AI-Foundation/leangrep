import CODE.Leangrep.RegexAutomata.Util.Search
import CODE.Leangrep.RegexAutomata.Util.Start

/-!
Port of `regex-automata-0.4.15/src/dfa/automaton.rs`: the `Automaton` trait (`:108`) as a
class, `start_state_forward` and `start_state_reverse` (`:281-330`), `StartError` (`:2092`)
and `fmt_state_indicator` (`:2207`).

Deliberate differences from Rust:
- The class holds the required methods and the two provided ones that implementations
  override (`universal_start_state`, `accelerator`, as fields with Rust's defaults). The other
  provided methods are functions after the class, as `Matcher.lean` does.
- `try_search_fwd` and `try_search_rev` are in `Dfa/Search.lean`, in this namespace
  (`Automaton.trySearchFwd`): they call `search::find_fwd`, which needs the class, and Lean
  modules cannot import each other.
- No prefilter: `get_prefilter` waits for Phase 12.
- Not ported: the overlapping searches (`try_search_overlapping_*`,
  `try_which_overlapping_matches`, `OverlappingState`), as for the PikeVM (P3.10).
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

/-- A DFA: a transition function over state IDs, its start states, and what makes a state
special. Rust's `Automaton` trait. -/
class Automaton (A : Type) where
  nextState : A → StateID → UInt8 → StateID
  nextStateUnchecked : A → StateID → UInt8 → StateID
  nextEoiState : A → StateID → StateID
  startState : A → Util.Start.Config → Except StartError StateID
  universalStartState : A → Anchored → Option StateID := fun _ _ => none
  isSpecialState : A → StateID → Bool
  isDeadState : A → StateID → Bool
  isQuitState : A → StateID → Bool
  isMatchState : A → StateID → Bool
  isStartState : A → StateID → Bool
  isAccelState : A → StateID → Bool
  patternLen : A → Nat
  matchLen : A → StateID → Nat
  matchPattern : A → StateID → Nat → PatternID
  hasEmpty : A → Bool
  isUtf8 : A → Bool
  isAlwaysStartAnchored : A → Bool
  accelerator : A → StateID → ByteArray := fun _ _ => ByteArray.empty

namespace Automaton
open Util.Start (Config)

/-- `start_state_forward`: the start state of a forward search of `input`. -/
def startStateForward [Automaton A] (dfa : A) (input : Input) : Except MatchError StateID :=
  match startState dfa (Config.fromInputForward input) with
  | .ok sid => .ok sid
  | .error (.quit byte) =>
    -- A quit byte needs a look-behind byte, so the start is at least 1.
    .error (MatchError.quit byte (input.start - 1))
  | .error (.unsupportedAnchored mode) => .error (MatchError.unsupportedAnchored mode)

/-- `start_state_reverse`: the start state of a reverse search of `input`. -/
def startStateReverse [Automaton A] (dfa : A) (input : Input) : Except MatchError StateID :=
  match startState dfa (Config.fromInputReverse input) with
  | .ok sid => .ok sid
  | .error (.quit byte) => .error (MatchError.quit byte input.end)
  | .error (.unsupportedAnchored mode) => .error (MatchError.unsupportedAnchored mode)

end Automaton

/-- `fmt_state_indicator`: two characters telling dead (`D`), quit (`Q`), start (`>`),
match (`*`) and accelerated (`A`) states apart. -/
def fmtStateIndicator [Automaton A] (dfa : A) (id : StateID) : String :=
  open Automaton in
  if isDeadState dfa id then if isStartState dfa id then "D>" else "D "
  else if isQuitState dfa id then "Q "
  else if isStartState dfa id then if isAccelState dfa id then "A>" else " >"
  else if isMatchState dfa id then if isAccelState dfa id then "A*" else " *"
  else if isAccelState dfa id then "A "
  else "  "

end Leangrep.RegexAutomata.Dfa

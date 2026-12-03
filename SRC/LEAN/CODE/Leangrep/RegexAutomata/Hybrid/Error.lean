import CODE.Leangrep.RegexAutomata.Hybrid.Id
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Error
import CODE.Leangrep.RegexAutomata.Util.Search

/-!
Port of `regex-automata-0.4.15/src/hybrid/error.rs`: the lazy DFA's `BuildError`,
`StartError` and `CacheError`, with Rust's `Display` texts.

Deliberate differences from Rust:
- Rust's structs wrapping a private `kind` enum (`BuildError`, `BuildErrorKind`) are one
  inductive each. `CacheError` is a structure with no field, as Rust's is a unit struct:
  `too_many_cache_clears` and `bad_efficiency` build the same value, and one text serves both.
- `StartError` is the lazy DFA's own type. Its `cache` kind is not in
  `Dfa/Automaton.lean`'s `StartError`, which a dense or sparse DFA returns.
- Not ported: `std::error::Error::source` (the NFA error under `BuildError.nfa`, the cache
  error under `StartError.cache`; the constructors hold them).
-/
namespace Leangrep.RegexAutomata.Hybrid

/-- An error from building a lazy DFA. -/
inductive BuildError where
  /-- The NFA did not compile. -/
  | nfa (err : Nfa.Thompson.BuildError)
  /-- The cache capacity given is below the minimum the NFA needs. -/
  | insufficientCacheCapacity (minimum «given» : Nat)
  /-- Too few state IDs fit in the ID space after the tag bits. -/
  | insufficientStateIdCapacity (err : LazyStateIDError)
  /-- A regex feature the lazy DFA lacks. -/
  | unsupported (msg : String)

namespace BuildError

def unsupportedDfaWordBoundaryUnicode : BuildError :=
  .unsupported <| "cannot build lazy DFAs for regexes with Unicode word " ++
    "boundaries; switch to ASCII word boundaries, or " ++
    "heuristically enable Unicode word boundaries or use a " ++
    "different regex engine"

/-- Rust's `Display`. -/
def toString : BuildError → String
  | .nfa _ => "error building NFA"
  | .insufficientCacheCapacity minimum «given» =>
    s!"given cache capacity ({«given»}) is smaller than minimum required ({minimum})"
  | .insufficientStateIdCapacity err => err.toString
  | .unsupported msg => s!"unsupported regex feature for DFAs: {msg}"

end BuildError

instance : ToString BuildError := ⟨BuildError.toString⟩

/-- The cache was cleared too often, or was too inefficient (`minimum_cache_clear_count`
and `minimum_bytes_per_state`). -/
structure CacheError where
  deriving BEq, Repr, Inhabited

namespace CacheError

def tooManyCacheClears : CacheError := {}
def badEfficiency : CacheError := {}

/-- Rust's `Display`. -/
def toString (_ : CacheError) : String := "lazy DFA cache has been cleared too many times"

end CacheError

instance : ToString CacheError := ⟨CacheError.toString⟩

/-- An error from computing a start state. -/
inductive StartError where
  /-- The cache gave up (`CacheError`) while computing the start state. -/
  | cache (err : CacheError)
  /-- The look-behind byte is a quit byte. -/
  | quit (byte : UInt8)
  /-- The DFA has no start states for this anchored mode. -/
  | unsupportedAnchored (mode : Anchored)
  deriving BEq, Repr, Inhabited

namespace StartError

/-- Rust's `Display`. -/
def toString : StartError → String
  | .cache _ => "error computing start state because of cache inefficiency"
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

end Leangrep.RegexAutomata.Hybrid

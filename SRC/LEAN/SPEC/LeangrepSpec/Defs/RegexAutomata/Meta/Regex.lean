import CODE.Leangrep.RegexAutomata.Meta.Regex
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.Memchr
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Literal
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Strategy
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa
import SPEC.LeangrepSpec.Defs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexAutomata/Meta/Regex.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkips)
/-- Memchr's Two-Way search agrees with the naive one on every finder `Finder.new` builds, on every haystack a `USize` can index:
tested, not proved (PLAN.md Phase 13, `hTW`; PR-60). -/
def TwoWayAgrees : Prop :=
  ∀ (needle h : ByteArray) (start stop : Nat), 0 < needle.size → h.size < USize.size →
    (Memchr.memmem.Finder.new needle).find h start stop = Memchr.memmem.findNaive h needle start stop

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
open Leangrep.RegexAutomata.Nfa.Thompson (PikeVM NFA Compiler PrefilterSkips)
/-- The caches a regex's own searches make and leave. -/
inductive Regex.CacheOf (re : Regex) : Cache → Prop
  | create : Regex.CacheOf re re.createCache
  | searchHalf (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchHalfWith input).run c).2
  | isMatch (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.isMatchWith input).run c).2
  | search (input : Input) (hsz : input.haystack.size < USize.size) (c : Cache) (h : Regex.CacheOf re c)
      (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchWith input).run c).2
  | searchSlots (input : Input) (hsz : input.haystack.size < USize.size) (slots : Array (Option Nat)) (c : Cache)
      (h : Regex.CacheOf re c) (hno : input.anchored = .no) :
      Regex.CacheOf re ((re.searchSlotsWith input slots).run c).2

end Leangrep.RegexAutomata.Meta

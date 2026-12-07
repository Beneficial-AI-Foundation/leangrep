import CODE.Leangrep.RegexAutomata.Meta.Strategy
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/RegexAutomata/Meta/Strategy.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
/-- What the wiring theorem is relative to, for a set `Valid` of caches (those `createCache` of this
regex makes and its searches leave). Not proved today: the oracle suites check `agrees`. -/
structure Hyp (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  hybrid_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (h.trySearch input)).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchNofail input).run c).2
  /-- When the lazy DFA answers, it answers as the PikeVM does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option Match), core.hybrid = some h →
    Valid c → ((Core.withHybrid (h.trySearch input)).run c).1 = .ok m →
    ((core.searchNofail input).run c).1 = m
  /-- The PikeVM's answer does not depend on which valid cache it runs on (reuse across searches). -/
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchNofail input).run c).1 = ((core.searchNofail input).run c').1

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
/-- What `Core.searchHalf_eq_nofail` is relative to: `Hyp`'s facts for the forward lazy DFA alone
(`Core.searchHalf` runs `h.forward.trySearchFwd` on the forward half of the lazy DFA's cache) and the
PikeVM's half search. Not proved today: the oracle suites check `agrees`. -/
structure HypHalf (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.searchHalfNofail input).run c).2
  /-- When the forward lazy DFA answers, it answers as the PikeVM's half search does. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.searchHalfNofail input).run c).1 = m
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.searchHalfNofail input).run c).1 = ((core.searchHalfNofail input).run c').1

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
/-- What `Core.isMatch_eq_nofail` is relative to: as `HypHalf`, for the Boolean `is_match`. -/
structure HypIsMatch (core : Core) (Valid : Cache → Prop) : Prop where
  create : Valid core.createCache
  fwd_keeps : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache), core.hybrid = some h → Valid c →
    Valid ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).2
  nofail_keeps : ∀ (input : Input) (c : Cache), Valid c → Valid ((core.isMatchNofail input).run c).2
  /-- When the forward lazy DFA answers, a match exists exactly when the PikeVM's `is_match` says so. -/
  agrees : ∀ (h : Hybrid.Regex) (input : Input) (c : Cache) (m : Option HalfMatch), core.hybrid = some h →
    Valid c → ((Core.withHybrid (Hybrid.Regex.onForward (h.forward.trySearchFwd input))).run c).1 = .ok m →
    ((core.isMatchNofail input).run c).1 = m.isSome
  independent : ∀ (input : Input) (c c' : Cache), Valid c → Valid c' →
    ((core.isMatchNofail input).run c).1 = ((core.isMatchNofail input).run c').1

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
/-- The slot arrays a caller gives `search_slots`: no more slots than the regex has, none of them set
(`Captures.all` and its kin make them so). With more slots than the regex has, the PikeVM's rows of slots
overlap (Rust's `setup_search` does the same) and it leaves slot 0 unset; with stale values in them, the plain
path (`copyMatchToSlots`, as Rust's) keeps the ones outside the match's pattern, which the PikeVM clears. -/
def Core.GoodSlots (core : Core) (slots : Array (Option Nat)) : Prop :=
  slots.size ≤ core.groupInfo.slotLen ∧ ∀ (i : Nat) (h : i < slots.size), slots[i] = none

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
/-- What `Core.searchSlots_eq_nofail` is relative to: `Hyp` (the plain path is `Core.search`) and the facts about
the capture search. Not proved today: the oracle suites check them. -/
structure HypSlots (core : Core) (Valid : Cache → Prop) : Prop where
  base : Hyp core Valid
  slots_keeps : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), Valid c →
    Valid ((core.searchSlotsNofail input slots).run c).2
  slots_independent : ∀ (input : Input) (slots : Array (Option Nat)) (c c' : Cache), core.GoodSlots slots →
    Valid c → Valid c' →
    ((core.searchSlotsNofail input slots).run c).1 = ((core.searchSlotsNofail input slots).run c').1
  /-- With room for no explicit group, the PikeVM's answer is the match `search` finds, copied. -/
  plain : ∀ (input : Input) (slots : Array (Option Nat)) (c : Cache), core.GoodSlots slots → Valid c →
    ¬ core.isCaptureSearchNeeded slots.size = true →
    ((core.searchSlotsNofail input slots).run c).1 =
      match ((core.searchNofail input).run c).1 with
      | none => (none, slots)
      | some m => (some m.pattern, copyMatchToSlots m slots)
  /-- When the lazy DFA finds no match, the PikeVM finds none and leaves the slots as they were. -/
  no_match : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache), core.hybrid = some h →
    core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
    ((Core.withHybrid (h.trySearch input)).run c).1 = .ok none →
    ((core.searchSlotsNofail input slots).run c).1 = (none, slots)
  /-- When the lazy DFA finds `m`, the PikeVM on `m`'s span, anchored to its pattern, gives the answer it gives
  on the whole input, and that answer names a pattern. -/
  span : ∀ (h : Hybrid.Regex) (input : Input) (slots : Array (Option Nat)) (c : Cache) (m : Match),
    core.hybrid = some h → core.GoodSlots slots → Valid c → core.isCaptureSearchNeeded slots.size = true →
    ((Core.withHybrid (h.trySearch input)).run c).1 = .ok (some m) →
    ((core.searchSlotsNofail { input with span := ⟨m.start, m.end⟩, anchored := .pattern m.pattern } slots).run c).1 =
        ((core.searchSlotsNofail input slots).run c).1 ∧
      ((core.searchSlotsNofail input slots).run c).1.1.isSome = true

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- Pattern `pid` of `hirs` matches `[s, e)` inside the search `input`, in its haystack up to its end
(`input.logical`, A-80). -/
def InputMatch (lm : LookMatcher) (hirs : Array Hir) (input : Input) (pid s e : Nat) : Prop :=
  ∃ hp : pid < hirs.size, input.start ≤ s ∧ e ≤ input.end ∧
    (match input.anchored with
      | .no => True
      | .yes => s = input.start
      | .pattern p => s = input.start ∧ pid = p.asUsize) ∧
    Matches lm input.logical input.haystackStart hirs[pid] s e

end Leangrep.RegexAutomata.Meta

namespace Leangrep.RegexAutomata.Meta
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Meta
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- The answer of a half search, against the HIRs. -/
def HalfSpec (lm : LookMatcher) (hirs : Array Hir) (input : Input) : Option HalfMatch → Prop
  | none => ∀ pid s e, ¬ InputMatch lm hirs input pid s e
  | some hm => ∃ s, InputMatch lm hirs input hm.pattern.asUsize s hm.offset ∧
      ∀ pid s' e', InputMatch lm hirs input pid s' e' → s ≤ s'

end Leangrep.RegexAutomata.Meta

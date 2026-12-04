import CODE.Leangrep.GrepRegex.Matcher
import SPEC.LeangrepSpec.Defs.AhoCorasick.Packed.RabinKarp
import SPEC.LeangrepSpec.Defs.GrepRegex.Literal
import SPEC.LeangrepSpec.Defs.Memchr
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Literal
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Regex
import SPEC.LeangrepSpec.Defs.RegexAutomata.Meta.Strategy
import SPEC.LeangrepSpec.Defs.RegexAutomata.Nfa.Thompson.Nfa
import SPEC.LeangrepSpec.Defs.RegexAutomata.Util.Prefilter
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir
import SPEC.LeangrepSpec.Defs.RegexSyntax.Hir.Interval
import SPEC.LeangrepSpec.Defs.RegexSyntax.Utf8

/-!
Definitions the specs are stated with, moved here from `PROOF/LeangrepProofs/GrepRegex/Matcher.lean` (the proofs about them
stay there). Their names and namespaces are unchanged.
-/

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- What `buildMany` makes of one HIR (`buildMany_built`): the main regex, the regex of inner
literals, and the line terminator guarantee. -/
structure RegexMatcher.Built (m : RegexMatcher) (hir : Hir) : Prop where
  wf : hir.WF
  regex : ∃ cfg : RegexAutomata.Config, cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧
    cfg.lineTerminator = '\n'.toUInt8 ∧ (Meta.Regex.builder.configure cfg).buildManyFromHir #[hir] = .ok m.regex
  fast : ∀ re, m.fastLineRegex = some re → ∃ (lits : Array ByteArray) (cfg : RegexAutomata.Config),
    cfg.utf8Empty = false ∧ cfg.matchKind = .leftmostFirst ∧ InnerSound hir lits ∧
    (∀ lit ∈ lits.toList, ∀ x ∈ lit.data.toList, m.nonMatchingBytes.contains x = false ∧
      ∀ lt, m.config.lineTerminator = some lt → x ≠ lt.asByte) ∧
    (Meta.Regex.builder.configure cfg).buildManyFromHir #[Hir.alternation (lits.map Hir.literal)] = .ok re
  lineTerm : ∀ lt, m.config.lineTerminator = some lt → ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat),
    Matches lm hay hs hir s e → ∀ j, s ≤ j → j < e → hay[j]! ≠ lt.asByte
  nonMatching : ∀ (lm : LookMatcher) (hay : ByteArray) (hs s e : Nat), Matches lm hay hs hir s e →
    ∀ j, s ≤ j → j < e → m.nonMatchingBytes.contains hay[j]! = false

end Leangrep.GrepRegex

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- The caches the matcher's own searches make and leave (`Matcher` methods only). -/
inductive RegexMatcher.CacheOf (m : RegexMatcher) : RegexCache → Prop
  | create : RegexMatcher.CacheOf m (Matcher.newCache m)
  | findAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findAt m hay pos c).1
  | shortestMatchAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.shortestMatchAt m hay pos c).1
  | capturesAt (hay : ByteArray) (pos : Nat) (hsz : hay.size < USize.size) (caps : RegexCaptures) (c : RegexCache)
      (h : RegexMatcher.CacheOf m c) : RegexMatcher.CacheOf m (Matcher.capturesAt m hay pos caps c).1
  | findWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache) (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findWindow m hay start c).1
  | findCandidateLineWindow (hay : ByteArray) (start : Nat) (hsz : hay.size < USize.size) (c : RegexCache)
        (h : RegexMatcher.CacheOf m c) :
      RegexMatcher.CacheOf m (Matcher.findCandidateLineWindow m hay start c).1

end Leangrep.GrepRegex

namespace Leangrep.GrepRegex
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir Leangrep.RegexAutomata
open Leangrep.RegexAutomata.Util.Look (LookMatcher)
/-- `hir` matches `[s, e)` of `hay` read from `pos` on (the window `hay[pos..]`). -/
def WindowMatch (hir : Hir) (hay : ByteArray) (pos s e : Nat) : Prop :=
  pos ≤ s ∧ e ≤ hay.size ∧ Matches ({} : LookMatcher) hay pos hir s e

end Leangrep.GrepRegex

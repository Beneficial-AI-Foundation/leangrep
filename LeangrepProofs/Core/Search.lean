import Leangrep.Core.Search

/-!
# Proofs about `Leangrep/Core/Search.lean` (PLAN.md P18.2b)

`SearchWorker.search` hands `searchWith` the search to run. It used to hand it a `fun`; it now
hands it `searchPathOn` or `searchStdinOn`, two definitions that exist so that the compiler makes
a copy of the search for each printer's sink. The two theorems say that each is the `fun` it
replaced: an equation between `IO` actions, true by unfolding the definition.

Main theorems: `searchPathOn_eq`, `searchStdinOn_eq`.
-/
namespace Leangrep.Core.SearchWorker

/-- `searchPathOn` is the search of a file that `search` used to write as a `fun`. -/
theorem searchPathOn_eq (searcher : Searcher) (matcher : PatternMatcher) (path : String)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    searchPathOn searcher matcher path sink cache lineBuffer =
      searcher.searchPath matcher cache path sink lineBuffer := rfl

/-- info: 'Leangrep.Core.SearchWorker.searchPathOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchPathOn_eq

/-- `searchStdinOn` is the search of stdin that `search` used to write as a `fun`. -/
theorem searchStdinOn_eq (searcher : Searcher) (matcher : PatternMatcher)
    {S : Type} [Searcher.Sink S IO] (sink : S) (cache : PatternCache)
    (lineBuffer : Searcher.LineBuffer) :
    searchStdinOn searcher matcher sink cache lineBuffer =
      searcher.searchReaderWith matcher cache Searcher.Stdin.mk sink lineBuffer := rfl

/-- info: 'Leangrep.Core.SearchWorker.searchStdinOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms searchStdinOn_eq

end Leangrep.Core.SearchWorker

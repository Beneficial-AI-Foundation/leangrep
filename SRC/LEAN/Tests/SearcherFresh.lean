import CODE.Leangrep.Searcher.IO

/-!
Wrappers of the searcher's entry points for the tests that are about something else than the
matcher's cache (P17.6b, PR-12, A-22): each makes a new cache with `Matcher.newCache` and drops
the one the search returns, which is what the entry points did before they took and returned it.
The tests of the cache itself (`Tests/SearcherCache.lean`, `Tests/SearchWorker.lean`) call the
entry points.
-/
namespace Leangrep.Searcher

variable {M Caps MErr Cache R S : Type} {m : Type → Type} [Matcher M Caps MErr Cache]
  [ToString MErr] [Monad m] [Sink S m]

/-- `searchSlice` on a new cache. -/
def searchSliceFresh (self : Searcher) (matcher : M) (slice : ByteArray) (writeTo : S) :
    m (Except SinkError S) :=
  (·.map (·.1)) <$> self.searchSlice matcher (Matcher.newCache matcher) slice writeTo

/-- `searchReader` on a new cache. -/
def searchReaderFresh [Reader R m] (self : Searcher) (matcher : M) (readFrom : R) (writeTo : S) :
    m (Except SinkError S) :=
  (·.map (·.1)) <$> self.searchReader matcher (Matcher.newCache matcher) readFrom writeTo

/-- `searchReaderWith` on a new cache. -/
def searchReaderWithFresh [Reader R m] (self : Searcher) (matcher : M) (readFrom : R)
    (writeTo : S) (lineBuffer : LineBuffer) : m (Except SinkError (S × LineBuffer)) :=
  (·.map fun (sink, lineBuffer, _) => (sink, lineBuffer)) <$>
    self.searchReaderWith matcher (Matcher.newCache matcher) readFrom writeTo lineBuffer

/-- `searchPath` on a new cache. -/
def searchPathFresh [Sink S IO] (self : Searcher) (matcher : M) (path : System.FilePath)
    (writeTo : S) (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer)) :=
  (·.map fun (sink, lineBuffer, _) => (sink, lineBuffer)) <$>
    self.searchPath matcher (Matcher.newCache matcher) path writeTo lineBuffer

/-- `searchFile` on a new cache. -/
def searchFileFresh [Sink S IO] (self : Searcher) (matcher : M) (file : IO.FS.Handle)
    (writeTo : S) (lineBuffer : LineBuffer) : IO (Except SinkError (S × LineBuffer)) :=
  (·.map fun (sink, lineBuffer, _) => (sink, lineBuffer)) <$>
    self.searchFile matcher (Matcher.newCache matcher) file writeTo lineBuffer

end Leangrep.Searcher

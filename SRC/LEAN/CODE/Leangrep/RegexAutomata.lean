import CODE.Leangrep.RegexAutomata.Meta.Regex

/-!
The crate root of the regex-automata port: `api`, the crate's contract (`Api.lean`) built
from `meta::Regex` (`Meta/Regex.lean`).
-/
namespace Leangrep.RegexAutomata
open Meta (Regex BuildError)
open Util (Captures)
open Util.Captures (GroupInfo)

/-- The regex-automata contract. -/
def api : Api Regex Captures GroupInfo BuildError where
  build syn config p := (Regex.Builder.new.configure config).syntax syn |>.build p
  buildMany syn config ps := (Regex.Builder.new.configure config).syntax syn |>.buildMany ps
  buildFromHir config h := (Regex.Builder.new.configure config).buildFromHir h
  buildManyFromHir config hs := (Regex.Builder.new.configure config).buildManyFromHir hs
  isMatch := Regex.isMatch
  find := Regex.find
  search := Regex.search
  searchHalf := Regex.searchHalf
  searchCaptures re input := re.searchCaptures input re.createCaptures
  findIter re input := (re.findIter input).toArray
  createCaptures := Regex.createCaptures
  patternLen := Regex.patternLen
  capturesLen := Regex.capturesLen
  groupInfo := Regex.groupInfo

end Leangrep.RegexAutomata

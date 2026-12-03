import CODE.Leangrep.GrepRegex.Matcher

/-!
The crate root of the grep-regex port (`ripgrep/crates/regex/src/lib.rs`): `api`, the crate's
contract (`Api.lean`) built from `RegexMatcherBuilder` (`GrepRegex/Matcher.lean`).
-/
namespace Leangrep.GrepRegex

/-- The grep-regex contract. -/
def api : Api RegexMatcher Error where
  build config := RegexMatcherBuilder.build { config }
  buildMany config := RegexMatcherBuilder.buildMany { config }

end Leangrep.GrepRegex

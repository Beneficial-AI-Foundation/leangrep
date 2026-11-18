import Leangrep.Globset.Glob
import Tests.Harness

/-!
Suite `glob`: the `syntax!`, `syntaxerr!` and `toregex!` tests of
`ripgrep/crates/globset/src/glob.rs` (PLAN.md P7.1), with Rust's names and expected values.
P7.2 adds the matching tests.
-/
namespace Tests.Glob
open Tests
open Leangrep.Globset

/-- `syntax!` (`syntax` is a Lean keyword): the glob parses with default options to these tokens. -/
def syntaxOk (name glob : String) (tokens : Array Token) : TestM Unit :=
  match Glob.new glob with
  | .ok g => checkEq name g.tokens tokens
  | .error e => fail name s!"unexpected error: {e}"

/-- `syntaxerr!`: the glob fails to parse with this error kind. -/
def syntaxerr (name glob : String) (kind : ErrorKind) : TestM Unit :=
  match Glob.new glob with
  | .ok g => fail name s!"parsed, tokens {repr g.tokens}"
  | .error e => checkEq name e.kind kind

/-- `toregex!`: the glob translates to `(?-u)` followed by `re`. -/
def toregex (name glob re : String) (opts : GlobOptions := {}) : TestM Unit :=
  match GlobBuilder.build { glob, opts } with
  | .ok g => checkEq name g.regex ("(?-u)" ++ re)
  | .error e => fail name s!"unexpected error: {e}"

def run : TestM Unit := do
  syntaxOk "literal1" "a" #[.literal 'a']
  syntaxOk "literal2" "ab" #[.literal 'a', .literal 'b']
  syntaxOk "any1" "?" #[.any]
  syntaxOk "any2" "a?b" #[.literal 'a', .any, .literal 'b']
  syntaxOk "seq1" "*" #[.zeroOrMore]
  syntaxOk "seq2" "a*b" #[.literal 'a', .zeroOrMore, .literal 'b']
  syntaxOk "seq3" "*a*b*" #[.zeroOrMore, .literal 'a', .zeroOrMore, .literal 'b', .zeroOrMore]
  syntaxOk "rseq1" "**" #[.recursivePrefix]
  syntaxOk "rseq2" "**/" #[.recursivePrefix]
  syntaxOk "rseq3" "/**" #[.recursiveSuffix]
  syntaxOk "rseq4" "/**/" #[.recursiveZeroOrMore]
  syntaxOk "rseq5" "a/**/b" #[.literal 'a', .recursiveZeroOrMore, .literal 'b']
  syntaxOk "cls1" "[a]" #[.«class» false #[('a', 'a')]]
  syntaxOk "cls2" "[!a]" #[.«class» true #[('a', 'a')]]
  syntaxOk "cls3" "[a-z]" #[.«class» false #[('a', 'z')]]
  syntaxOk "cls4" "[!a-z]" #[.«class» true #[('a', 'z')]]
  syntaxOk "cls5" "[-]" #[.«class» false #[('-', '-')]]
  syntaxOk "cls6" "[]]" #[.«class» false #[(']', ']')]]
  syntaxOk "cls7" "[*]" #[.«class» false #[('*', '*')]]
  syntaxOk "cls8" "[!!]" #[.«class» true #[('!', '!')]]
  syntaxOk "cls9" "[a-]" #[.«class» false #[('a', 'a'), ('-', '-')]]
  syntaxOk "cls10" "[-a-z]" #[.«class» false #[('-', '-'), ('a', 'z')]]
  syntaxOk "cls11" "[a-z-]" #[.«class» false #[('a', 'z'), ('-', '-')]]
  syntaxOk "cls12" "[-a-z-]" #[.«class» false #[('-', '-'), ('a', 'z'), ('-', '-')]]
  syntaxOk "cls13" "[]-z]" #[.«class» false #[(']', 'z')]]
  syntaxOk "cls14" "[--z]" #[.«class» false #[('-', 'z')]]
  syntaxOk "cls15" "[ --]" #[.«class» false #[(' ', '-')]]
  syntaxOk "cls16" "[0-9a-z]" #[.«class» false #[('0', '9'), ('a', 'z')]]
  syntaxOk "cls17" "[a-z0-9]" #[.«class» false #[('a', 'z'), ('0', '9')]]
  syntaxOk "cls18" "[!0-9a-z]" #[.«class» true #[('0', '9'), ('a', 'z')]]
  syntaxOk "cls19" "[!a-z0-9]" #[.«class» true #[('a', 'z'), ('0', '9')]]
  syntaxOk "cls20" "[^a]" #[.«class» true #[('a', 'a')]]
  syntaxOk "cls21" "[^a-z]" #[.«class» true #[('a', 'z')]]
  syntaxerr "err_unclosed1" "[" .unclosedClass
  syntaxerr "err_unclosed2" "[]" .unclosedClass
  syntaxerr "err_unclosed3" "[!" .unclosedClass
  syntaxerr "err_unclosed4" "[!]" .unclosedClass
  syntaxerr "err_range1" "[z-a]" (.invalidRange 'z' 'a')
  syntaxerr "err_range2" "[z--]" (.invalidRange 'z' '-')
  syntaxerr "err_alt1" "{a,b" .unclosedAlternates
  syntaxerr "err_alt2" "{a,{b,c}" .unclosedAlternates
  syntaxerr "err_alt3" "a,b}" .unopenedAlternates
  syntaxerr "err_alt4" "{a,b}}" .unopenedAlternates
  toregex "allow_unclosed_class_single" "[" "^\\[$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_many" "[abc" "^\\[abc$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_empty1" "[]" "^\\[\\]$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_empty2" "[][" "^\\[\\]\\[$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_negated_unclosed" "[!" "^\\[!$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_negated_empty" "[!]" "^\\[!\\]$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_brace1" "{[abc,xyz}" "^(?:\\[abc|xyz)$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_brace2" "{[abc,[xyz}" "^(?:\\[abc|\\[xyz)$" { allowUnclosedClass := true }
  toregex "allow_unclosed_class_brace3" "{[abc],[xyz}" "^(?:[abc]|\\[xyz)$" { allowUnclosedClass := true }
  toregex "re_empty" "" "^$"
  toregex "re_casei" "a" "(?i)^a$" { caseInsensitive := true }
  toregex "re_slash1" "?" "^[^/]$" { literalSeparator := true }
  toregex "re_slash2" "*" "^[^/]*$" { literalSeparator := true }
  toregex "re1" "a" "^a$"
  toregex "re2" "?" "^.$"
  toregex "re3" "*" "^.*$"
  toregex "re4" "a?" "^a.$"
  toregex "re5" "?a" "^.a$"
  toregex "re6" "a*" "^a.*$"
  toregex "re7" "*a" "^.*a$"
  toregex "re8" "[*]" "^[\\*]$"
  toregex "re9" "[+]" "^[\\+]$"
  toregex "re10" "+" "^\\+$"
  toregex "re11" "☃" "^\\xe2\\x98\\x83$"
  toregex "re12" "**" "^.*$"
  toregex "re13" "**/" "^.*$"
  toregex "re14" "**/*" "^(?:/?|.*/).*$"
  toregex "re15" "**/**" "^.*$"
  toregex "re16" "**/**/*" "^(?:/?|.*/).*$"
  toregex "re17" "**/**/**" "^.*$"
  toregex "re18" "**/**/**/*" "^(?:/?|.*/).*$"
  toregex "re19" "a/**" "^a/.*$"
  toregex "re20" "a/**/**" "^a/.*$"
  toregex "re21" "a/**/**/**" "^a/.*$"
  toregex "re22" "a/**/b" "^a(?:/|/.*/)b$"
  toregex "re23" "a/**/**/b" "^a(?:/|/.*/)b$"
  toregex "re24" "a/**/**/**/b" "^a(?:/|/.*/)b$"
  toregex "re25" "**/b" "^(?:/?|.*/)b$"
  toregex "re26" "**/**/b" "^(?:/?|.*/)b$"
  toregex "re27" "**/**/**/b" "^(?:/?|.*/)b$"
  toregex "re28" "a**" "^a.*.*$"
  toregex "re29" "**a" "^.*.*a$"
  toregex "re30" "a**b" "^a.*.*b$"
  toregex "re31" "***" "^.*.*.*$"
  toregex "re32" "/a**" "^/a.*.*$"
  toregex "re33" "/**a" "^/.*.*a$"
  toregex "re34" "/a**b" "^/a.*.*b$"
  toregex "re35" "{a,b}" "^(?:a|b)$"
  toregex "re36" "{a,{b,c}}" "^(?:a|(?:b|c))$"
  toregex "re37" "{{a,b},{c,d}}" "^(?:(?:a|b)|(?:c|d))$"
  -- Not in Rust: the error message, and a non-ASCII class bound.
  checkEq "error display" ((Glob.new "[z-a]").toOption.isNone, match Glob.new "[z-a]" with
    | .error e => toString e | .ok _ => "") (true, "error parsing glob '[z-a]': invalid range; 'z' > 'a'")
  toregex "class with non-ASCII bounds" "[α-ω]" "^[\\xce\\xb1-\\xcf\\x89]$"
  toregex "escaped star" "\\*" "^\\*$"
  toregex "backslash not an escape" "\\*" "^\\\\.*$" { backslashEscape := false }
  syntaxerr "dangling escape" "a\\" .danglingEscape
  toregex "empty alternates kept" "{,a}" "^(?:|a)$" { emptyAlternates := true }
  toregex "empty alternates dropped" "{,a}" "^(?:a)$"
  toregex "all alternates empty" "x{}" "^x$"

end Tests.Glob

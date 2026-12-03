import CODE.Leangrep.Globset
import Tests.Harness
import Tests.Golden

/-!
Suite `glob`: the tests of globset with Rust's names and expected values: `syntax!`,
`syntaxerr!`, `toregex!` (P7.1), `matches!` and `nmatches!` of `glob.rs`, the `name!`, `ext!`
and `normalize!` cases of `pathutil.rs`, the tests of `lib.rs` (P7.2), and every record of
`testdata/golden/glob.jsonl`.

Cases under `#[cfg(not(unix))]` are not ported (D-014): `matchslash2` and `matchslash5` in
their Windows forms, `matchbackslash8`, and `normal3` and `normal4` in their Windows forms.
`debug` of `lib.rs` is not ported (no `Debug` forms). `GlobStrategic` is not ported (D-013),
so `matches!` checks the matcher and a one-glob set.
-/
namespace Tests.Glob
open Tests
open Leangrep.Globset

-- BEGIN matchesB (PLAN.md P13.17: the same text in LeangrepProofs/Globset/Glob.lean and Tests/Glob.lean)
/-- ASCII case folding, as `(?i)` does in a `(?-u)` regex. -/
def foldByte (ci : Bool) (b : UInt8) : UInt8 := if ci && 65 ≤ b && b ≤ 90 then b + 32 else b

/-- The byte members of a class, as the `(?-u)` regex reads the escaped text: a bound that is not
ASCII contributes its UTF-8 bytes one by one, and a range runs from the last byte of its start to
the first byte of its end. -/
def classItems (ranges : Array (Char × Char)) : List (UInt8 × UInt8) :=
  ranges.toList.flatMap fun (s, e) =>
    let bs := String.utf8EncodeChar s
    if s == e then bs.map fun b => (b, b)
    else
      let be := String.utf8EncodeChar e
      (bs.dropLast.map fun b => (b, b)) ++ [(bs.getLast!, be.head!)] ++ (be.tail.map fun b => (b, b))

/-- Is the byte in the class? With `ci`, a letter is in if either of its cases is. -/
def classHasB (ci negated : Bool) (ranges : Array (Char × Char)) (x : UInt8) : Bool :=
  let items := classItems ranges
  let inSet := fun (y : UInt8) => items.any fun it => it.1 ≤ y && y ≤ it.2
  let up := 65 ≤ x && x ≤ 90
  let lo := 97 ≤ x && x ≤ 122
  (inSet x || (ci && ((up && inSet (x + 32)) || (lo && inSet (x - 32))))) != negated

/-- Do the tokens match exactly these bytes? One branch per token, every split tried. Token lists
with an alternation are outside this program (it answers `false`). -/
def matchesB (o : GlobOptions) : List Token → List UInt8 → Bool
  | [], w => w.isEmpty
  | .literal c :: ts, w =>
    let u := String.utf8EncodeChar c
    u.length ≤ w.length && (w.take u.length).map (foldByte o.caseInsensitive) == u.map (foldByte o.caseInsensitive) &&
      matchesB o ts (w.drop u.length)
  | .any :: ts, w => match w with
    | b :: r => !(o.literalSeparator && b == 47) && matchesB o ts r
    | [] => false
  | .zeroOrMore :: ts, w => (List.range (w.length + 1)).any fun k =>
      !(o.literalSeparator && (w.take k).contains 47) && matchesB o ts (w.drop k)
  | .recursivePrefix :: ts, w => (List.range (w.length + 1)).any fun k =>
      (k == 0 || (w.take k).getLast? == some 47) && matchesB o ts (w.drop k)
  | .recursiveSuffix :: ts, w => match w with
    | b :: rest => b == 47 && (List.range (rest.length + 1)).any fun k => matchesB o ts (rest.drop k)
    | [] => false
  | .recursiveZeroOrMore :: ts, w => match w with
    | b :: rest => b == 47 && (matchesB o ts rest ||
        (List.range rest.length).any fun k => rest[k]? == some 47 && matchesB o ts (rest.drop (k + 1)))
    | [] => false
  | .class negated ranges :: ts, w => match w with
    | b :: r => classHasB o.caseInsensitive negated ranges b && matchesB o ts r
    | [] => false
  | .alternates _ :: _, _ => false

/-- The glob matches the path, as a program (the glob `**` alone matches everything). -/
def globMatchesB (g : Glob) (p : ByteArray) : Bool :=
  g.tokens == #[.recursivePrefix] || matchesB g.opts g.tokens.toList p.data.toList
-- END matchesB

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

/-- Build with options, then check the matcher and a one-glob set on `path`. -/
def matchCase (name glob path : String) (expected : Bool) (opts : GlobOptions) : TestM Unit :=
  match GlobBuilder.build { glob, opts } with
  | .error e => fail name s!"unexpected error: {e}"
  | .ok g => match GlobSetBuilder.build #[g] with
    | .error e => fail name s!"set: unexpected error: {e}"
    | .ok set => checkEq name (g.compileMatcher.isMatch path, set.isMatch path) (expected, expected)

/-- `matches!` (`matches` is a Lean keyword). -/
def matchesOk (name glob path : String) (opts : GlobOptions := {}) : TestM Unit :=
  matchCase name glob path true opts

/-- `nmatches!`. -/
def nmatches (name glob path : String) (opts : GlobOptions := {}) : TestM Unit :=
  matchCase name glob path false opts

def matchTests : TestM Unit := do
  matchesOk "match1" "a" "a"
  matchesOk "match2" "a*b" "a_b"
  matchesOk "match3" "a*b*c" "abc"
  matchesOk "match4" "a*b*c" "a_b_c"
  matchesOk "match5" "a*b*c" "a___b___c"
  matchesOk "match6" "abc*abc*abc" "abcabcabcabcabcabcabc"
  matchesOk "match7" "a*a*a*a*a*a*a*a*a" "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  matchesOk "match8" "a*b[xyz]c*d" "abxcdbxcddd"
  matchesOk "match9" "*.rs" ".rs"
  matchesOk "match10" "☃" "☃"
  matchesOk "matchrec1" "some/**/needle.txt" "some/needle.txt"
  matchesOk "matchrec2" "some/**/needle.txt" "some/one/needle.txt"
  matchesOk "matchrec3" "some/**/needle.txt" "some/one/two/needle.txt"
  matchesOk "matchrec4" "some/**/needle.txt" "some/other/needle.txt"
  matchesOk "matchrec5" "**" "abcde"
  matchesOk "matchrec6" "**" ""
  matchesOk "matchrec7" "**" ".asdf"
  matchesOk "matchrec8" "**" "/x/.asdf"
  matchesOk "matchrec9" "some/**/**/needle.txt" "some/needle.txt"
  matchesOk "matchrec10" "some/**/**/needle.txt" "some/one/needle.txt"
  matchesOk "matchrec11" "some/**/**/needle.txt" "some/one/two/needle.txt"
  matchesOk "matchrec12" "some/**/**/needle.txt" "some/other/needle.txt"
  matchesOk "matchrec13" "**/test" "one/two/test"
  matchesOk "matchrec14" "**/test" "one/test"
  matchesOk "matchrec15" "**/test" "test"
  matchesOk "matchrec16" "/**/test" "/one/two/test"
  matchesOk "matchrec17" "/**/test" "/one/test"
  matchesOk "matchrec18" "/**/test" "/test"
  matchesOk "matchrec19" "**/.*" ".abc"
  matchesOk "matchrec20" "**/.*" "abc/.abc"
  matchesOk "matchrec21" "**/foo/bar" "foo/bar"
  matchesOk "matchrec22" ".*/**" ".abc/abc"
  matchesOk "matchrec23" "test/**" "test/"
  matchesOk "matchrec24" "test/**" "test/one"
  matchesOk "matchrec25" "test/**" "test/one/two"
  matchesOk "matchrec26" "some/*/needle.txt" "some/one/needle.txt"
  matchesOk "matchrange1" "a[0-9]b" "a0b"
  matchesOk "matchrange2" "a[0-9]b" "a9b"
  matchesOk "matchrange3" "a[!0-9]b" "a_b"
  matchesOk "matchrange4" "[a-z123]" "1"
  matchesOk "matchrange5" "[1a-z23]" "1"
  matchesOk "matchrange6" "[123a-z]" "1"
  matchesOk "matchrange7" "[abc-]" "-"
  matchesOk "matchrange8" "[-abc]" "-"
  matchesOk "matchrange9" "[-a-c]" "b"
  matchesOk "matchrange10" "[a-c-]" "b"
  matchesOk "matchrange11" "[-]" "-"
  matchesOk "matchrange12" "a[^0-9]b" "a_b"
  matchesOk "matchpat1" "*hello.txt" "hello.txt"
  matchesOk "matchpat2" "*hello.txt" "gareth_says_hello.txt"
  matchesOk "matchpat3" "*hello.txt" "some/path/to/hello.txt"
  matchesOk "matchpat4" "*hello.txt" "some\\path\\to\\hello.txt"
  matchesOk "matchpat5" "*hello.txt" "/an/absolute/path/to/hello.txt"
  matchesOk "matchpat6" "*some/path/to/hello.txt" "some/path/to/hello.txt"
  matchesOk "matchpat7" "*some/path/to/hello.txt" "a/bigger/some/path/to/hello.txt"
  matchesOk "matchescape" "_[[]_[]]_[?]_[*]_!_" "_[_]_?_*_!_"
  matchesOk "matchcasei1" "aBcDeFg" "aBcDeFg" { caseInsensitive := true }
  matchesOk "matchcasei2" "aBcDeFg" "abcdefg" { caseInsensitive := true }
  matchesOk "matchcasei3" "aBcDeFg" "ABCDEFG" { caseInsensitive := true }
  matchesOk "matchcasei4" "aBcDeFg" "AbCdEfG" { caseInsensitive := true }
  matchesOk "matchalt1" "a,b" "a,b"
  matchesOk "matchalt2" "," ","
  matchesOk "matchalt3" "{a,b}" "a"
  matchesOk "matchalt4" "{a,b}" "b"
  matchesOk "matchalt5" "{**/src/**,foo}" "abc/src/bar"
  matchesOk "matchalt6" "{**/src/**,foo}" "foo"
  matchesOk "matchalt7" "{[}],foo}" "}"
  matchesOk "matchalt8" "{foo}" "foo"
  matchesOk "matchalt9" "{}" ""
  matchesOk "matchalt10" "{,}" ""
  matchesOk "matchalt11" "{*.foo,*.bar,*.wat}" "test.foo"
  matchesOk "matchalt12" "{*.foo,*.bar,*.wat}" "test.bar"
  matchesOk "matchalt13" "{*.foo,*.bar,*.wat}" "test.wat"
  matchesOk "matchalt14" "foo{,.txt}" "foo.txt"
  nmatches "matchalt15" "foo{,.txt}" "foo"
  matchesOk "matchalt16" "foo{,.txt}" "foo" { backslashEscape := true, emptyAlternates := true }
  matchesOk "matchalt17" "{a,b{c,d}}" "bc"
  matchesOk "matchalt18" "{a,b{c,d}}" "bd"
  matchesOk "matchalt19" "{a,b{c,d}}" "a"
  matchesOk "matchslash1" "abc/def" "abc/def" { literalSeparator := true }
  nmatches "matchslash2" "abc?def" "abc/def" { literalSeparator := true }
  nmatches "matchslash3" "abc*def" "abc/def" { literalSeparator := true }
  matchesOk "matchslash4" "abc[/]def" "abc/def" { literalSeparator := true }
  nmatches "matchslash5" "abc\\def" "abc/def" { literalSeparator := true }
  matchesOk "matchbackslash1" "\\[" "[" { backslashEscape := true }
  matchesOk "matchbackslash2" "\\?" "?" { backslashEscape := true }
  matchesOk "matchbackslash3" "\\*" "*" { backslashEscape := true }
  matchesOk "matchbackslash4" "\\[a-z]" "\\a" { backslashEscape := false }
  matchesOk "matchbackslash5" "\\?" "\\a" { backslashEscape := false }
  matchesOk "matchbackslash6" "\\*" "\\\\" { backslashEscape := false }
  matchesOk "matchbackslash7" "\\a" "a"
  nmatches "matchnot1" "a*b*c" "abcd"
  nmatches "matchnot2" "abc*abc*abc" "abcabcabcabcabcabcabca"
  nmatches "matchnot3" "some/**/needle.txt" "some/other/notthis.txt"
  nmatches "matchnot4" "some/**/**/needle.txt" "some/other/notthis.txt"
  nmatches "matchnot5" "/**/test" "test"
  nmatches "matchnot6" "/**/test" "/one/notthis"
  nmatches "matchnot7" "/**/test" "/notthis"
  nmatches "matchnot8" "**/.*" "ab.c"
  nmatches "matchnot9" "**/.*" "abc/ab.c"
  nmatches "matchnot10" ".*/**" "a.bc"
  nmatches "matchnot11" ".*/**" "abc/a.bc"
  nmatches "matchnot12" "a[0-9]b" "a_b"
  nmatches "matchnot13" "a[!0-9]b" "a0b"
  nmatches "matchnot14" "a[!0-9]b" "a9b"
  nmatches "matchnot15" "[!-]" "-"
  nmatches "matchnot16" "*hello.txt" "hello.txt-and-then-some"
  nmatches "matchnot17" "*hello.txt" "goodbye.txt"
  nmatches "matchnot18" "*some/path/to/hello.txt" "some/path/to/hello.txt-and-then-some"
  nmatches "matchnot19" "*some/path/to/hello.txt" "some/other/path/to/hello.txt"
  nmatches "matchnot20" "a" "foo/a"
  nmatches "matchnot21" "./foo" "foo"
  nmatches "matchnot22" "**/foo" "foofoo"
  nmatches "matchnot23" "**/foo/bar" "foofoo/bar"
  nmatches "matchnot24" "/*.c" "mozilla-sha1/sha1.c"
  nmatches "matchnot25" "*.c" "mozilla-sha1/sha1.c" { literalSeparator := true }
  nmatches "matchnot26" "**/m4/ltoptions.m4" "csharp/src/packages/repositories.config" { literalSeparator := true }
  nmatches "matchnot27" "a[^0-9]b" "a0b"
  nmatches "matchnot28" "a[^0-9]b" "a9b"
  nmatches "matchnot29" "[^-]" "-"
  nmatches "matchnot30" "some/*/needle.txt" "some/needle.txt"
  nmatches "matchrec31" "some/*/needle.txt" "some/one/two/needle.txt" { literalSeparator := true }
  nmatches "matchrec32" "some/*/needle.txt" "some/one/two/three/needle.txt" { literalSeparator := true }
  nmatches "matchrec33" ".*/**" ".abc"
  nmatches "matchrec34" "foo/**" "foo"

def pathutilTests : TestM Unit := do
  let b (s : String) := s.toUTF8
  let name (n path : String) (e : Option String) :=
    checkEq n ((Pathutil.fileName (b path)).map (·.toList)) (e.map (b · |>.toList))
  name "name1" "foo/bar" (some "bar")
  name "name2" "foo" (some "foo")
  name "name3" "foo/.." none
  name "name4" "" none
  let ext (n fileName : String) (e : Option String) :=
    checkEq n ((Pathutil.fileNameExt (b fileName)).map (·.toList)) (e.map (b · |>.toList))
  ext "ext1" "foo.rs" (some ".rs")
  ext "ext2" ".rs" (some ".rs")
  ext "ext3" "..rs" (some ".rs")
  ext "ext4" "" none
  ext "ext5" "foo" none
  let normalize (n path e : String) := checkEq n (Pathutil.normalizePath (b path)).toList (b e).toList
  normalize "normal1" "foo" "foo"
  normalize "normal2" "foo/bar" "foo/bar"
  normalize "normal3" "foo\\bar" "foo\\bar"
  normalize "normal4" "foo\\bar/baz" "foo\\bar/baz"

/-- `build_glob_set`. -/
def buildGlobSet (globs : Array String) : Except Error GlobSet := do
  GlobSetBuilder.build (← globs.mapM Glob.new)

def setTest (name : String) (globs : Array String) (body : GlobSet → TestM Unit) : TestM Unit :=
  match buildGlobSet globs with
  | .ok set => body set
  | .error e => fail name s!"unexpected error: {e}"

def libTests : TestM Unit := do
  setTest "set_works" #["src/**/*.rs", "*.c", "src/lib.rs"] fun set => do
    check "set_works/1" (set.isMatch "foo.c")
    check "set_works/2" (set.isMatch "src/foo.c")
    check "set_works/3" (!set.isMatch "foo.rs")
    check "set_works/4" (!set.isMatch "tests/foo.rs")
    check "set_works/5" (set.isMatch "src/foo.rs")
    check "set_works/6" (set.isMatch "src/grep/src/main.rs")
    check "set_works/7" (!set.matchesAll "src/lib.rs")
    check "set_works/8" (!set.matchesAll "src/a/b.c")
    checkEq "set_works/9" (set.«matches» "src/lib.rs") #[0, 2]
  setTest "empty_set_works" #[] fun set => do
    check "empty_set_works/1" (!set.isMatch "")
    check "empty_set_works/2" (!set.isMatch "a")
    check "empty_set_works/3" (set.matchesAll "a")
  setTest "matches_all_literals" #["abc", "def"] fun set => do
    check "matches_all_literals/1" (!set.matchesAll "abc")
    check "matches_all_literals/2" (!set.matchesAll "def")
  setTest "matches_all_literals" #["abc"] fun set =>
    check "matches_all_literals/3" (set.matchesAll "abc")
  setTest "matches_all_basename_literals" #["**/abc", "**/a.c"] fun set => do
    check "matches_all_basename_literals/1" (!set.matchesAll "foo/abc")
    check "matches_all_basename_literals/2" (!set.matchesAll "foo/a.c")
  setTest "matches_all_basename_literals" #["**/a.c"] fun set =>
    check "matches_all_basename_literals/3" (set.matchesAll "foo/a.c")
  setTest "matches_all_extensions" #["**/*.rs", "**/*.c"] fun set => do
    check "matches_all_extensions/1" (!set.matchesAll "foo/a.rs")
    check "matches_all_extensions/2" (!set.matchesAll "foo/a.c")
  setTest "matches_all_extensions" #["**/*.rs", "*.rs"] fun set =>
    check "matches_all_extensions/3" (set.matchesAll "foo/a.rs")
  setTest "matches_all_required_extensions" #["*.rs", "**/m*.rs", "a/*.rs"] fun set => do
    check "matches_all_required_extensions/1" (set.matchesAll "a/main.rs")
    check "matches_all_required_extensions/2" (!set.matchesAll "main.rs")
    check "matches_all_required_extensions/3" (!set.matchesAll "a/lib.rs")
  setTest "matches_all_prefix" #["a*", "ab*", "ab/c*"] fun set => do
    check "matches_all_prefix/1" (set.matchesAll "ab/c/def")
    check "matches_all_prefix/2" (set.matchesAll "ab/cd")
    check "matches_all_prefix/3" (!set.matchesAll "abc")
    check "matches_all_prefix/4" (!set.matchesAll "ab/x")
    check "matches_all_prefix/5" (!set.matchesAll "a")
  setTest "matches_all_suffix" #["*.rs", "*s", "*/main.rs"] fun set => do
    check "matches_all_suffix/1" (set.matchesAll "a/b/c/main.rs")
    check "matches_all_suffix/2" (!set.matchesAll "foo.rs")
    check "matches_all_suffix/3" (!set.matchesAll "as")
  match do
      GlobSet.new #[← GlobBuilder.build { glob := "c*", opts := { caseInsensitive := true } },
        ← Glob.new "*{rs,c}"] with
  | .error e => fail "matches_all_regex" s!"unexpected error: {e}"
  | .ok set => do
    check "matches_all_regex/1" (set.matchesAll "c/main.rs")
    check "matches_all_regex/2" (set.matchesAll "C/main.c")
    check "matches_all_regex/3" (!set.matchesAll "Ca")
    check "matches_all_regex/4" (!set.matchesAll "foo.c")
  let set : GlobSet := default
  check "default_set_is_empty_works/1" (!set.isMatch "")
  check "default_set_is_empty_works/2" (!set.isMatch "a")
  checkEq "escape/1" (escape "foo") "foo"
  checkEq "escape/2" (escape "foo*") "foo[*]"
  checkEq "escape/3" (escape "[]") "[[][]]"
  checkEq "escape/4" (escape "*?") "[*][?]"
  checkEq "escape/5" (escape "src/**/*.rs") "src/[*][*]/[*].rs"
  checkEq "escape/6" (escape "bar[ab]baz") "bar[[]ab[]]baz"
  checkEq "escape/7" (escape "bar[!!]!baz") "bar[[]!![]]!baz"
  setTest "set_does_not_remember" #["*foo*", "*bar*", "*quux*"] fun set => do
    checkEq "set_does_not_remember/1" (set.«matches» "ZfooZquuxZ") #[0, 2]
    checkEq "set_does_not_remember/2" (set.«matches» "nada") #[]
  -- Not in Rust: `len`, candidates from bytes, and `api`.
  setTest "len" #["a", "b"] fun set => checkEq "len" set.len 2
  let c := Candidate.fromBytes (ByteArray.mk #[0x61, 0x2f, 0xff, 0x2e, 0x72, 0x73])
  checkEq "candidate from bytes" (c.basename.toList, c.ext.toList) ([0xff, 0x2e, 0x72, 0x73], [0x2e, 0x72, 0x73])
  check "candidate with a non-UTF-8 byte" ((Glob.new "a/*.rs").toOption.map (·.compileMatcher.isMatchCandidate c) == some true)
  -- P11.15c: `Candidate.new` of an OS string is the path's bytes (`Os.encode`): the bytes of a name
  -- that is not UTF-8, and the four bytes of a valid U+10FFFF (four escapes in the string).
  let osc (bs : List UInt8) := Candidate.new (Leangrep.Os.decode (ByteArray.mk bs.toArray))
  checkEq "candidate new, name not UTF-8" (osc [0x61, 0x2f, 0xff, 0x62]).path.toList [0x61, 0x2f, 0xff, 0x62]
  checkEq "candidate new, U+10FFFF" (osc [0x61, 0xf4, 0x8f, 0xbf, 0xbf]).path.toList [0x61, 0xf4, 0x8f, 0xbf, 0xbf]
  check "candidate new, glob over a U+10FFFF name"
    ((Glob.new ("*" ++ (Char.ofNat 0x10FFFF).toString ++ "*")).toOption.map
      (·.compileMatcher.isMatchCandidate (osc [0x61, 0xf4, 0x8f, 0xbf, 0xbf])) == some true)
  check "api" (match api.build {} "*.c" with
    | .ok g => api.isMatch (api.compileMatcher g) "x.c" && api.regex g == "(?-u)^.*\\.c$"
    | .error _ => false)

/-- Parse an option list of the golden file (`litsep,casei`). -/
def goldenOpts (s : String) : Except String GlobOptions :=
  (s.splitOn ",").foldlM (init := {}) fun o w => match w with
    | "" => pure o
    | "litsep" => pure { o with literalSeparator := true }
    | "casei" => pure { o with caseInsensitive := true }
    | "nobsesc" => pure { o with backslashEscape := false }
    | "ealtre" => pure { o with emptyAlternates := true }
    | w => throw s!"bad option {w}"

/-- Every record of `glob.jsonl`: the error, or the regex and, for each path, whether the
matcher and a one-glob set match. One check per (glob, options, path). -/
def goldenTests : TestM Unit := do
  let records ← Golden.load "glob"
  let some header := records[0]? | fail "glob.jsonl" "empty"
  let .ok paths := header.getObjValAs? (Array String) "paths" | fail "glob.jsonl" "no paths"
  let mut triples := 0
  for j in records.extract 1 records.size do
    let r : Except String (String × Nat) := do
      let glob ← j.getObjValAs? String "glob"
      let optsText ← j.getObjValAs? String "opts"
      let opts ← goldenOpts optsText
      let name := s!"golden {repr glob} [{optsText}]"
      match GlobBuilder.build { glob, opts }, j.getObjValAs? String "error" with
      | .error e, .ok msg => return (if toString e == msg then "" else s!"{name}: error {e}, expected {msg}", 1)
      | .error e, .error _ => return (s!"{name}: unexpected error {e}", 1)
      | .ok _, .ok msg => return (s!"{name}: built, expected error {msg}", 1)
      | .ok g, .error _ =>
        let re ← j.getObjValAs? String "regex"
        if g.regex != re then return (s!"{name}: regex {g.regex}, expected {re}", 1)
        let bits := (← j.getObjValAs? String "matches").toList
        if bits.length != paths.size then throw s!"{name}: {bits.length} bits"
        let m := g.compileMatcher
        let set ← (GlobSetBuilder.build #[g]).mapError toString
        let mut bad := #[]
        for h : i in [0:paths.size] do
          let want := bits[i]! == '1'
          if m.isMatch paths[i] != want || set.isMatch paths[i] != want then
            bad := bad.push s!"{repr paths[i]} (expected {want})"
        return (if bad.isEmpty then "" else s!"{name}: wrong on {bad}", paths.size)
    match r with
    | .error e => fail "glob.jsonl" e
    | .ok (msg, n) =>
      triples := triples + n
      if msg.isEmpty then pass else fail "glob.jsonl" msg
  check "glob.jsonl checks (glob, options, path) ≥ 100000" (triples ≥ 100000) s!"{triples}"
  IO.println s!"glob: glob.jsonl: {records.size - 1} records, {triples} (glob, options, path) checks"

/-- One `extract!` case: build `pat` with `opts`, and `f` of it is `expect`. -/
def ex [BEq α] [Repr α] (name pat : String) (f : Glob → α) (expect : α)
    (opts : GlobOptions := {}) : TestM Unit :=
  match (GlobBuilder.build { glob := pat, opts }).toOption with
  | some g => checkEq name (f g) expect
  | none => fail name "glob did not parse"

/-- The `extract!` tests of `glob.rs`: the literal-extraction methods. `casei` and `slashlit` are
the Rust test's `CASEI` and `SLASHLIT`. -/
def extractTests : TestM Unit := do
  let casei : GlobOptions := { caseInsensitive := true }
  let slashlit : GlobOptions := { literalSeparator := true }
  ex "extract_lit1" "foo" Glob.literal (some "foo")
  ex "extract_lit2" "foo" Glob.literal none casei
  ex "extract_lit3" "/foo" Glob.literal (some "/foo")
  ex "extract_lit4" "/foo/" Glob.literal (some "/foo/")
  ex "extract_lit5" "/foo/bar" Glob.literal (some "/foo/bar")
  ex "extract_lit6" "*.foo" Glob.literal none
  ex "extract_lit7" "foo/bar" Glob.literal (some "foo/bar")
  ex "extract_lit8" "**/foo/bar" Glob.literal none
  ex "extract_basetoks1" "**/foo" Glob.basenameTokens (some #[.literal 'f', .literal 'o', .literal 'o'])
  ex "extract_basetoks2" "**/foo" Glob.basenameTokens none casei
  ex "extract_basetoks3" "**/foo" Glob.basenameTokens
    (some #[.literal 'f', .literal 'o', .literal 'o']) slashlit
  ex "extract_basetoks4" "*foo" Glob.basenameTokens none slashlit
  ex "extract_basetoks5" "*foo" Glob.basenameTokens none
  ex "extract_basetoks6" "**/fo*o" Glob.basenameTokens none
  ex "extract_basetoks7" "**/fo*o" Glob.basenameTokens
    (some #[.literal 'f', .literal 'o', .zeroOrMore, .literal 'o']) slashlit
  ex "extract_ext1" "**/*.rs" Glob.ext (some ".rs")
  ex "extract_ext2" "**/*.rs.bak" Glob.ext none
  ex "extract_ext3" "*.rs" Glob.ext (some ".rs")
  ex "extract_ext4" "a*.rs" Glob.ext none
  ex "extract_ext5" "/*.c" Glob.ext none
  ex "extract_ext6" "*.c" Glob.ext none slashlit
  ex "extract_ext7" "*.c" Glob.ext (some ".c")
  ex "extract_req_ext1" "*.rs" Glob.requiredExt (some ".rs")
  ex "extract_req_ext2" "/foo/bar/*.rs" Glob.requiredExt (some ".rs")
  ex "extract_req_ext3" "/foo/bar/*.rs" Glob.requiredExt (some ".rs")
  ex "extract_req_ext4" "/foo/bar/.rs" Glob.requiredExt (some ".rs")
  ex "extract_req_ext5" ".rs" Glob.requiredExt (some ".rs")
  ex "extract_req_ext6" "./rs" Glob.requiredExt none
  ex "extract_req_ext7" "foo" Glob.requiredExt none
  ex "extract_req_ext8" ".foo/" Glob.requiredExt none
  ex "extract_req_ext9" "foo/" Glob.requiredExt none
  ex "extract_prefix1" "/foo" Glob.prefix (some "/foo")
  ex "extract_prefix2" "/foo/*" Glob.prefix (some "/foo/")
  ex "extract_prefix3" "**/foo" Glob.prefix none
  ex "extract_prefix4" "foo/**" Glob.prefix (some "foo/")
  ex "extract_suffix1" "**/foo/bar" Glob.suffix (some ("/foo/bar", true))
  ex "extract_suffix2" "*/foo/bar" Glob.suffix (some ("/foo/bar", false))
  ex "extract_suffix3" "*/foo/bar" Glob.suffix none slashlit
  ex "extract_suffix4" "foo/bar" Glob.suffix (some ("foo/bar", false))
  ex "extract_suffix5" "*.foo" Glob.suffix (some (".foo", false))
  ex "extract_suffix6" "*.foo" Glob.suffix none slashlit
  ex "extract_suffix7" "**/*_test" Glob.suffix (some ("_test", false))
  ex "extract_baselit1" "**/foo" Glob.basenameLiteral (some "foo")
  ex "extract_baselit2" "foo" Glob.basenameLiteral none
  ex "extract_baselit3" "*foo" Glob.basenameLiteral none
  ex "extract_baselit4" "*/foo" Glob.basenameLiteral none

/-- P12.10a: a set with strategies answers as one regex per glob does (`isMatch`, `matches`,
and `matchesAll` for one glob), on fixed-seed globs built from fragments that reach every
strategy, over paths from a small alphabet. Each strategy must be exercised. -/
def strategyTests : TestM Unit := do
  let frags : Array String := #["a", "b", ".", "/", "*", "**/", "/**", "?", ".rs", "x/", "[ab]",
    "{a,b}", "*.rs", "ab", "/a", "a/b"]
  let segs : Array String := #["a", "b", ".", "/", "rs", "x", "ab", ".rs", "a.rs", "b.a"]
  let mut g : Rng := {}
  let mut pairs := 0
  let mut seen : Array Bool := Array.replicate 10 false
  let idx : MatchStrategy → Nat
    | .literal _ => 0 | .basenameLiteral _ => 1 | .extension _ => 2 | .prefix _ => 3
    | .suffix _ _ => 4 | .requiredExtension _ => 5 | .regex => 6
    -- P13.20's three: `tokenStrategyTests` requires them, this test only Rust's seven
    | .basenamePrefix _ => 7 | .basenameSuffix _ => 8 | .component _ => 9
  for _ in [0:700] do
    let (nGlobs, g1) := g.below 8
    g := g1
    let mut globs : Array Glob := #[]
    for _ in [0:nGlobs + 1] do
      let (nf, g1) := g.below 4
      let (lit, g2) := g1.below 2
      let (ci, g3) := g2.below 6
      g := g3
      let mut pat := ""
      for _ in [0:nf + 1] do
        let (f, g1) := g.below frags.size
        g := g1
        pat := pat ++ frags[f]!
      let opts : GlobOptions := { literalSeparator := lit == 1, caseInsensitive := ci == 0 }
      if let .ok gl := GlobBuilder.build { glob := pat, opts } then
        seen := seen.modify (idx (MatchStrategy.new gl)) fun _ => true
        globs := globs.push gl
    let .ok set := GlobSet.new globs
      | fail "strategies" "GlobSet.new failed"; continue
    let ms := globs.map (·.compileMatcher)
    let noComponent := globs.all fun gl => match MatchStrategy.new gl with
      | .suffix _ true => false | _ => true
    for _ in [0:20] do
      let (np, g1) := g.below 5
      g := g1
      let mut path := ""
      for _ in [0:np] do
        let (sg, g1) := g.below segs.size
        g := g1
        path := path ++ segs[sg]!
      let want := (Array.range ms.size).filter fun i => ms[i]!.isMatch path
      pairs := pairs + 1
      let c := Candidate.new path
      if set.matchesCandidate c != want || set.isMatch path != !want.isEmpty then
        fail "strategies" s!"globs {globs.map (·.glob)} path {path}: set {set.matchesCandidate c}, regexes {want}"
      if globs.size == 1 && noComponent && set.matchesAll path != !want.isEmpty then
        fail "strategies" s!"matchesAll: globs {globs.map (·.glob)} path {path}"
  check s!"strategies: {pairs} pairs" (pairs ≥ 10000)
  check s!"strategies: every strategy exercised {seen}" ((seen.extract 0 7).all fun b => b)

/-- P12.10b: the prefix and suffix strategies (on the packed Rabin-Karp) against one regex per
glob. Sets of `X/**` (prefix) and `**/X/Y`, `**/X` and `X*` (suffix, literal separator off for
the last) globs over a three-letter alphabet, so needles share prefixes and suffixes, equal the
path, and are longer than it; paths include the empty one. -/
def prefixSuffixTests : TestM Unit := do
  let alpha := #["a", "b", "/"]
  let mut g : Rng := {}
  let word (g : Rng) (maxLen : Nat) : String × Rng := Id.run do
    let (n, g) := g.below maxLen
    let mut g := g
    let mut w := ""
    for _ in [0:n + 1] do
      let (i, g1) := g.below alpha.size
      g := g1
      w := w ++ alpha[i]!
    return (w, g)
  let mut pairs := 0
  let mut nPre := 0
  let mut nSuf := 0
  for _ in [0:600] do
    let (nGlobs, g1) := g.below 8
    g := g1
    let mut globs : Array Glob := #[]
    for _ in [0:nGlobs + 1] do
      let (w, g1) := word g 4
      let (kind, g2) := g1.below 4
      g := g2
      let w := w.replace "/" "x"
      let (pat, lit) := match kind with
        | 0 => (w ++ "/**", true) | 1 => ("**/" ++ w ++ "/ab", true)
        | 2 => ("**/" ++ w, true) | _ => ("*" ++ w ++ "ba", false)
      if let .ok gl := GlobBuilder.build { glob := pat, opts := { literalSeparator := lit } } then
        match MatchStrategy.new gl with
        | .prefix _ => nPre := nPre + 1
        | .suffix _ _ => nSuf := nSuf + 1
        | _ => pure ()
        globs := globs.push gl
    let .ok set := GlobSet.new globs
      | fail "prefixsuffix" "GlobSet.new failed"; continue
    let ms := globs.map (·.compileMatcher)
    for _ in [0:20] do
      let (path, g1) := word g 7
      let (path, g1) := if path.length % 5 == 0 then ("", g1) else (path, g1)
      g := g1
      let want := (Array.range ms.size).filter fun i => ms[i]!.isMatch path
      pairs := pairs + 1
      if set.«matches» path != want || set.isMatch path != !want.isEmpty then
        fail "prefixsuffix" s!"globs {globs.map (·.glob)} path {path}: set {set.«matches» path}, regexes {want}"
  check s!"prefixsuffix: {pairs} pairs" (pairs ≥ 10000)
  check s!"prefixsuffix: {nPre} prefix and {nSuf} suffix globs" (nPre > 500 && nSuf > 500)

/-- P13.17: `matchesB`, the runnable form of the proof library's glob semantics (the block above
is the same text as in `LeangrepProofs/Globset/Glob.lean`; `scripts/lint.sh` compares the two),
against Rust globset's recorded answers, against each glob's regex on a grid of short paths,
and against what each match strategy claims. Globs with an alternation are outside `matchesB`
and are skipped. A path ending in `..` has no file name for globset, so Rust's basename and
extension strategies may differ from the glob's regex there: those paths are counted apart. -/
def semanticsTests : TestM Unit := do
  let noAlt (ts : Array Token) : Bool :=
    ts.all fun t => match t with
      | .alternates _ => false
      | _ => true
  -- (1) Rust's answers
  let records ← Golden.load "glob"
  let some header := records[0]? | fail "semantics" "glob.jsonl is empty"
  let .ok gpaths := header.getObjValAs? (Array String) "paths" | fail "semantics" "glob.jsonl has no paths"
  let mut golden := 0
  let mut goldenBad := 0
  for j in records.extract 1 records.size do
    let r : Except String (Glob × Array Char) := do
      let glob ← j.getObjValAs? String "glob"
      let opts ← goldenOpts (← j.getObjValAs? String "opts")
      let bits ← j.getObjValAs? String "matches"
      let g ← (GlobBuilder.build { glob, opts }).mapError toString
      return (g, bits.toList.toArray)
    let .ok (g, bits) := r | continue
    if !noAlt g.tokens then continue
    for h : i in [0:gpaths.size] do
      golden := golden + 1
      if globMatchesB g gpaths[i].toUTF8 != (bits[i]! == '1') then
        goldenBad := goldenBad + 1
        if goldenBad ≤ 3 then fail "semantics" s!"glob.jsonl: glob {repr g.glob} path {repr gpaths[i]}"
  check s!"semantics: {golden} comparisons with glob.jsonl, {goldenBad} wrong" (golden ≥ 100000 && goldenBad == 0)
  -- (2) the regex and (3) the strategies, on every glob of one to three pieces
  let pieces : Array String := #["a", "b", ".", "/", "*", "**", "?", "[ab]", "[!a]", "\\*", "é", "[a-é]"]
  let mut globTexts : Array String := #["**/*.a", "**/*.", "**/a/b", "**/.a", "**/a*", "**/*a", "**/a/*.[ab]",
    "**/a.b", "*.ab", "a/**/b", "a/**/*", "**/a/**", "**/..", "**/.*"]
  for x in pieces do
    globTexts := globTexts.push x
    for y in pieces do
      globTexts := globTexts.push (x ++ y)
      for z in pieces do globTexts := globTexts.push (x ++ y ++ z)
  -- every path over `a`, `b`, `.`, `/` of up to four bytes, and a few with other bytes
  let mut paths : Array ByteArray := #[ByteArray.empty]
  let mut layer : Array ByteArray := #[ByteArray.empty]
  for _ in [0:4] do
    let mut next := #[]
    for p in layer do
      for b in #[97, 98, 46, 47] do next := next.push (p.push b)
    paths := paths ++ next
    layer := next
  for s in ["é", "a/é", "A", "a/A", "*", "a\nb", "ab/..", "../a", "a/b/.."] do paths := paths.push s.toUTF8
  paths := paths.push ⟨#[0xFF]⟩ |>.push ⟨#[97, 47, 0xC3]⟩
  let isDotDot (p : ByteArray) : Bool :=
    p == "..".toUTF8 || (p.size ≥ 3 && p.extract (p.size - 3) p.size == "/..".toUTF8)
  let mut regexN := 0
  let mut regexBad := 0
  let mut stratN := 0
  let mut stratBad := 0
  let mut dotdotN := 0
  let mut dotdotBad := 0
  for opts in [({ literalSeparator := true, backslashEscape := true, allowUnclosedClass := true } : GlobOptions),
      {}, { literalSeparator := true, caseInsensitive := true }] do
    for t in globTexts do
      let .ok g := GlobBuilder.build { glob := t, opts } | continue
      if !noAlt g.tokens then continue
      let .ok re := newRegex g.re | continue
      let strat := MatchStrategy.new g
      for p in paths do
        let s := globMatchesB g p
        regexN := regexN + 1
        if s != re.isMatch (.new p) then
          regexBad := regexBad + 1
          if regexBad ≤ 3 then fail "semantics" s!"regex: glob {repr t} path {p.toList}: matchesB {s}"
        let c := Candidate.fromBytes p
        -- `literal`, `basenameLiteral`, `ext` and `requiredExt` hold from the extractor; `prefix`
        -- and `suffix` only from the strategy (an all-literal glob has both: PLAN.md P13.17)
        let claims : List (Option Bool) := [
          g.literal.map fun lit => s == (p == lit.toUTF8),
          g.basenameLiteral.map fun lit => s == (c.basename == lit.toUTF8),
          g.ext.map fun ext => s == (c.ext == ext.toUTF8),
          g.requiredExt.map fun ext => !s || c.ext == ext.toUTF8,
          match strat with
          | .prefix pre => some (s == Strategy.startsWith pre.toUTF8 p)
          | .suffix suf comp =>
            some (s == (Strategy.endsWith suf.toUTF8 p || (comp && p == (suf.drop 1).toString.toUTF8)))
          | _ => none]
        for claim in claims do
          let some ok := claim | continue
          if isDotDot p then
            dotdotN := dotdotN + 1
            if !ok then dotdotBad := dotdotBad + 1
          else
            stratN := stratN + 1
            if !ok then
              stratBad := stratBad + 1
              if stratBad ≤ 3 then fail "semantics" s!"strategy: glob {repr t} path {p.toList}: matchesB {s}"
  check s!"semantics: {regexN} comparisons with the regexes, {regexBad} wrong" (regexN ≥ 1000000 && regexBad == 0)
  check s!"semantics: {stratN} strategy claims on paths with a file name, {stratBad} wrong"
    (stratN ≥ 100000 && stratBad == 0)
  IO.println s!"glob: semantics: {golden} golden, {regexN} regex, {stratN} strategy claims; on paths ending in `..`: {dotdotBad} of {dotdotN} claims differ (Rust's own gap)"

/-- P13.18: the three extractors that are not Rust's (`basenamePrefix`, `basenameSuffix`,
`componentLiteral`) and `Pathutil.lastComponent`: examples, then each extractor's claim against
`matchesB` on the grid of `semanticsTests`' paths, those ending in `..` included (unlike
`fileName`, `lastComponent` gives a last component `..` as it is). -/
def extractorTests : TestM Unit := do
  let slashlit : GlobOptions := { literalSeparator := true }
  ex "extract_basepre1" "**/foo*" Glob.basenamePrefix (some "foo") slashlit
  ex "extract_basepre2" "**/foo*" Glob.basenamePrefix none
  ex "extract_basepre3" "**/*" Glob.basenamePrefix none slashlit
  ex "extract_basepre4" "**/foo*bar" Glob.basenamePrefix none slashlit
  ex "extract_basepre5" "foo*" Glob.basenamePrefix none slashlit
  ex "extract_basepre6" "**/f?o*" Glob.basenamePrefix none slashlit
  ex "extract_basepre7" "**/.*" Glob.basenamePrefix (some ".") slashlit
  ex "extract_basesuf1" "**/*foo" Glob.basenameSuffix (some "foo") slashlit
  ex "extract_basesuf2" "**/*foo" Glob.basenameSuffix none
  ex "extract_basesuf3" "**/*.tar.gz" Glob.basenameSuffix (some ".tar.gz") slashlit
  ex "extract_basesuf4" "**/*foo*" Glob.basenameSuffix none slashlit
  ex "extract_basesuf5" "*foo" Glob.basenameSuffix none slashlit
  ex "extract_complit1" "**/foo/*.[ch]" Glob.componentLiteral (some "foo/") slashlit
  ex "extract_complit2" "**/foo*bar" Glob.componentLiteral (some "foo") slashlit
  ex "extract_complit3" "**/foo/*" Glob.componentLiteral (some "foo/")
  ex "extract_complit4" "**/*foo" Glob.componentLiteral none slashlit
  ex "extract_complit5" "foo/*" Glob.componentLiteral none slashlit
  ex "extract_complit6" "**/foo/*" Glob.componentLiteral none { caseInsensitive := true }
  let last (n path want : String) :=
    checkEq n (Pathutil.lastComponent path.toUTF8).toList want.toUTF8.toList
  last "last1" "foo" "foo"
  last "last2" "a/b/foo" "foo"
  last "last3" "a/b/" ""
  last "last4" "" ""
  last "last5" "/" ""
  last "last6" "a/.." ".."
  last "last7" ".." ".."
  last "last8" "/foo" "foo"
  -- the claims, on every glob of one to four pieces and every path of up to four bytes
  let pieces : Array String := #["**/", "a", "b", ".", "/", "*", "?", "[ab]"]
  let mut globTexts : Array String := #[]
  for w in pieces do
    for x in pieces do
      globTexts := globTexts.push (w ++ x)
      for y in pieces do
        globTexts := globTexts.push (w ++ x ++ y)
        for z in pieces do globTexts := globTexts.push (w ++ x ++ y ++ z)
  let mut paths : Array ByteArray := #[ByteArray.empty]
  let mut layer : Array ByteArray := #[ByteArray.empty]
  for _ in [0:4] do
    let mut next := #[]
    for p in layer do
      for b in #[97, 98, 46, 47] do next := next.push (p.push b)
    paths := paths ++ next
    layer := next
  for s in ["a/b/..", "ab/..", "b/a/b", "a/ab", "ba/b/a"] do paths := paths.push s.toUTF8
  let mut n : Array Nat := #[0, 0, 0]
  let mut bad := 0
  for opts in [({ literalSeparator := true, backslashEscape := true, allowUnclosedClass := true } : GlobOptions), {}] do
    for t in globTexts do
      let .ok g := GlobBuilder.build { glob := t, opts } | continue
      for p in paths do
        let s := globMatchesB g p
        let lastC := Pathutil.lastComponent p
        -- `lit` at the start of a component: at 0, or right after a `/`
        let atComponent (lit : ByteArray) : Bool :=
          (List.range (p.size + 1)).any fun st =>
            (st == 0 || p[st - 1]! == 47) && Strategy.startsWith lit (p.extract st p.size)
        let claims : List (Option Bool) := [
          g.basenamePrefix.map fun lit => s == Strategy.startsWith lit.toUTF8 lastC,
          g.basenameSuffix.map fun lit => s == Strategy.endsWith lit.toUTF8 lastC,
          g.componentLiteral.map fun lit => !s || atComponent lit.toUTF8]
        for h : k in [0:claims.length] do
          let some ok := claims[k] | continue
          n := n.modify k (· + 1)
          if !ok then
            bad := bad + 1
            if bad ≤ 3 then fail "extractors" s!"claim {k}: glob {repr t} path {p.toList}: matchesB {s}"
  check s!"extractors: claims {n} (prefix, suffix, component), {bad} wrong"
    (n[0]! ≥ 5000 && n[1]! ≥ 5000 && n[2]! ≥ 50000 && bad == 0)
  IO.println s!"glob: extractors: {n} claims (basename prefix, basename suffix, component literal), {bad} wrong"

/-- P13.20: the three strategies that are not Rust's (basename prefix, basename suffix, a
literal at a component start) against one regex per glob, under gitignore's options. Words over
`a`, `b`, `.`; paths over those and `/`, so they end in `/`, in `.` and in `..`, are empty, and
hold a needle at a component start, inside a component, and twice. Unlike Rust's basename and
extension strategies, these must agree with the regex on a path ending in `..` too. -/
def tokenStrategyTests : TestM Unit := do
  let mut g : Rng := {}
  let word (alpha : Array String) (g : Rng) (maxLen : Nat) : String × Rng := Id.run do
    let (n, g) := g.below maxLen
    let mut g := g
    let mut w := ""
    for _ in [0:n + 1] do
      let (i, g1) := g.below alpha.size
      g := g1
      w := w ++ alpha[i]!
    return (w, g)
  let opts : GlobOptions := { literalSeparator := true, backslashEscape := true, allowUnclosedClass := true }
  let mut pairs := 0
  let mut dotdot := 0
  let mut hits := 0
  let mut nPre := 0
  let mut nSuf := 0
  let mut nComp := 0
  for _ in [0:700] do
    let (nGlobs, g1) := g.below 8
    g := g1
    let mut globs : Array Glob := #[]
    for _ in [0:nGlobs + 1] do
      let (w, g1) := word #["a", "b", "."] g 3
      let (kind, g2) := g1.below 4
      g := g2
      let pat := match kind with
        | 0 => "**/" ++ w ++ "*" | 1 => "**/*" ++ w
        | 2 => "**/" ++ w ++ "/*" | _ => "**/" ++ w ++ "*b"
      if let .ok gl := GlobBuilder.build { glob := pat, opts } then
        -- `**/*.a` is Rust's extension strategy, which has its own gap on `..`: not this test's
        match MatchStrategy.new gl with
        | .basenamePrefix _ => nPre := nPre + 1; globs := globs.push gl
        | .basenameSuffix _ => nSuf := nSuf + 1; globs := globs.push gl
        | .component _ => nComp := nComp + 1; globs := globs.push gl
        | _ => pure ()
    let .ok set := GlobSet.new globs
      | fail "tokenstrategies" "GlobSet.new failed"; continue
    let ms := globs.map (·.compileMatcher)
    for _ in [0:20] do
      let (path, g1) := word #["a", "b", ".", "/"] g 7
      let (path, g1) := if path.length % 5 == 0 then ("", g1) else (path, g1)
      g := g1
      let want := (Array.range ms.size).filter fun i => ms[i]!.isMatch path
      pairs := pairs + 1
      hits := hits + want.size
      if path == ".." || path.endsWith "/.." then dotdot := dotdot + 1
      if set.«matches» path != want || set.isMatch path != !want.isEmpty then
        fail "tokenstrategies" s!"globs {globs.map (·.glob)} path {path}: set {set.«matches» path}, regexes {want}"
      if globs.size == 1 && set.matchesAll path != !want.isEmpty then
        fail "tokenstrategies" s!"matchesAll: globs {globs.map (·.glob)} path {path}"
  check s!"tokenstrategies: {pairs} pairs, {hits} matching (glob, path), {dotdot} paths ending in .."
    (pairs ≥ 10000 && hits ≥ 2000 && dotdot ≥ 200)
  check s!"tokenstrategies: {nPre} basename-prefix, {nSuf} basename-suffix, {nComp} component globs"
    (nPre > 500 && nSuf > 300 && nComp > 500)

/-- P13.51: what the ten tables of `GlobSet.new` hold, read through the strategies of a built set. Each
glob's `MatchStrategy` says which table(s) and key it is filed under; a table's contents must be the
ascending indices of those globs (a map: per key; an array: `(needle, i)` in order). An unpopulated
table has no strategy. Returns (keys, globs filed) over the ten tables. -/
def tablesCheck (globs : Array Glob) (set : GlobSet) : TestM (Nat × Nat × Nat) := do
  let mut litE : Array (ByteArray × Nat) := #[]
  let mut baseE : Array (ByteArray × Nat) := #[]
  let mut extE : Array (ByteArray × Nat) := #[]
  let mut preE : Array (ByteArray × Nat) := #[]
  let mut sufE : Array (ByteArray × Nat) := #[]
  let mut reqE : Array (ByteArray × Nat) := #[]
  let mut bpreE : Array (ByteArray × Nat) := #[]
  let mut bsufE : Array (ByteArray × Nat) := #[]
  let mut compE : Array (ByteArray × Nat) := #[]
  let mut regE : Array Nat := #[]
  for i in [0:globs.size] do
    match MatchStrategy.new globs[i]! with
    | .literal l => litE := litE.push (l.toUTF8, i)
    | .basenameLiteral l => baseE := baseE.push (l.toUTF8, i)
    | .extension e => extE := extE.push (e.toUTF8, i)
    | .prefix p => preE := preE.push (p.toUTF8, i)
    | .suffix s c =>
      if c then litE := litE.push ((s.drop 1).toString.toUTF8, i)
      sufE := sufE.push (s.toUTF8, i)
    | .requiredExtension e => reqE := reqE.push (e.toUTF8, i)
    | .basenamePrefix l => bpreE := bpreE.push (l.toUTF8, i)
    | .basenameSuffix l => bsufE := bsufE.push (l.toUTF8, i)
    | .component l => compE := compE.push (l.toUTF8, i)
    | .regex => regE := regE.push i
  let keysOf (es : Array (ByteArray × Nat)) : Array ByteArray :=
    es.foldl (fun acc (k, _) => if acc.contains k then acc else acc.push k) #[]
  let mapOk (kvs : List (ByteArray × List Nat)) (es : Array (ByteArray × Nat)) : Bool :=
    kvs.length == (keysOf es).size && kvs.all fun (k, v) => v == (es.filter (·.1 == k)).toList.map (·.2)
  let mut keys := 0
  let mut filed := 0
  let strat := fun {α : Type} (f : Strategy → Option α) => set.strats.findSome? f
  let m1 := strat fun s => match s with | .literal m => some m | _ => none
  let m2 := strat fun s => match s with | .basenameLiteral m => some m | _ => none
  let m3 := strat fun s => match s with | .extension m => some m | _ => none
  let m4 := strat fun s => match s with | .requiredExtension m => some m | _ => none
  let a1 := strat fun s => match s with | .prefix l _ => some l | _ => none
  let a2 := strat fun s => match s with | .suffix l _ => some l | _ => none
  let a3 := strat fun s => match s with | .basenamePrefix l _ => some l | _ => none
  let a4 := strat fun s => match s with | .basenameSuffix l _ => some l | _ => none
  let a5 := strat fun s => match s with | .component l _ => some l | _ => none
  let a6 := strat fun s => match s with | .regex l => some l | _ => none
  for (name, got, es) in [
      ("lits", (m1.getD {}).toList.map (fun (k, v) => (k, v.toList)), litE),
      ("baseLits", (m2.getD {}).toList.map (fun (k, v) => (k, v.toList)), baseE),
      ("exts", (m3.getD {}).toList.map (fun (k, v) => (k, v.toList)), extE),
      ("requiredExts", (m4.getD {}).toList.map (fun (k, v) => (k, v.toList.map (·.1))), reqE)] do
    keys := keys + got.length
    filed := filed + es.size
    check s!"tables: {name}" (mapOk got es)
  for (name, got, es) in [
      ("prefixes", (a1.getD #[]).toList, preE), ("suffixes", (a2.getD #[]).toList, sufE),
      ("basePrefixes", (a3.getD #[]).toList, bpreE), ("baseSuffixes", (a4.getD #[]).toList, bsufE),
      ("components", ((a5.getD #[]).toList.map fun (k, i, _) => (k, i)), compE)] do
    filed := filed + es.size
    check s!"tables: {name}" (got == es.toList)
  filed := filed + regE.size
  check "tables: regexes" ((a6.getD #[]).toList.map (·.1) == regE.toList)
  -- P13.52: the strategies are the populated tables, once each, in Rust's order
  let kindOf : Strategy → Nat := fun s => match s with
    | .extension _ => 0 | .basenameLiteral _ => 1 | .literal _ => 2 | .suffix _ _ => 3 | .prefix _ _ => 4
    | .basenameSuffix _ _ => 5 | .basenamePrefix _ _ => 6 | .requiredExtension _ => 7
    | .component _ _ => 8 | .regex _ => 9
  let populated : List Nat := ([(0, extE.size), (1, baseE.size), (2, litE.size), (3, sufE.size), (4, preE.size),
    (5, bsufE.size), (6, bpreE.size), (7, reqE.size), (8, compE.size), (9, regE.size)].filter (·.2 != 0)).map (·.1)
  check "strategies: the populated kinds in Rust's order" (set.strats.toList.map kindOf == populated)
  check "strategies: the set's length" (set.len == globs.size)
  return (keys, filed, populated.length)

/-- P13.15: `GlobSet.matchesCandidate_spec`, run: a set of every third glob of one to three pieces (over
500 globs under each of three option sets; nine of the ten strategies occur, the regex strategy most) returns, for every
path that has a file name (`HasName`: empty, or `Pathutil.fileName` is some), exactly the ascending
indices `i` with `globMatchesB globs[i] p`. Globs with an alternation are outside `matchesB` and left
out of the set. -/
def setSpecTests : TestM Unit := do
  let noAlt (ts : Array Token) : Bool :=
    ts.all fun t => match t with
      | .alternates _ => false
      | _ => true
  let pieces : Array String := #["a", "b", ".", "/", "*", "**", "?", "[ab]", "[!a]", "\\*", "é", "[a-é]"]
  let mut globTexts : Array String := #["**/*.a", "**/*.", "**/a/b", "**/.a", "**/a*", "**/*a", "**/a/*.[ab]",
    "**/a.b", "*.ab", "a/**/b", "a/**/*", "**/a/**", "**/..", "**/.*"]
  for x in pieces do
    globTexts := globTexts.push x
    for y in pieces do
      globTexts := globTexts.push (x ++ y)
      for z in pieces do globTexts := globTexts.push (x ++ y ++ z)
  let mut paths : Array ByteArray := #[ByteArray.empty]
  let mut layer : Array ByteArray := #[ByteArray.empty]
  for _ in [0:4] do
    let mut next := #[]
    for p in layer do
      for b in #[97, 98, 46, 47] do next := next.push (p.push b)
    paths := paths ++ next
    layer := next
  for s in ["é", "a/é", "A", "a/A", "*", "a\nb", "ab/..x", "../a", "a/b/.x"] do paths := paths.push s.toUTF8
  paths := paths.push ⟨#[0xFF]⟩ |>.push ⟨#[97, 47, 0xC3]⟩
  let hasName (p : ByteArray) : Bool := p.isEmpty || (Pathutil.fileName p).isSome
  let named := paths.filter hasName
  let mut sets := 0
  let mut nGlobs := 0
  let mut nRegex := 0
  let mut nReq := 0
  let mut nComp := 0
  let mut kinds : Array String := #[]
  let mut tKeys := 0
  let mut tFiled := 0
  let mut tStrats := 0
  let mut pairs := 0
  let mut hits := 0
  let mut bad := 0
  for opts in [({ literalSeparator := true, backslashEscape := true, allowUnclosedClass := true } : GlobOptions),
      {}, { literalSeparator := true, caseInsensitive := true }] do
    let mut globs : Array Glob := #[]
    let mut k := 0
    for t in globTexts do
      k := k + 1
      if k % 3 != 0 then continue
      let .ok g := GlobBuilder.build { glob := t, opts } | continue
      if !noAlt g.tokens then continue
      globs := globs.push g
    let .ok set := GlobSet.new globs | fail "setspec" "GlobSet.new failed"; continue
    sets := sets + 1
    nGlobs := nGlobs + globs.size
    let (tk, tf, ts) ← tablesCheck globs set
    tStrats := tStrats + ts
    tKeys := tKeys + tk
    tFiled := tFiled + tf
    for g in globs do
      let name := ((toString (repr (MatchStrategy.new g))).splitOn " ").headD ""
      if !kinds.contains name then kinds := kinds.push name
      if name == "Leangrep.Globset.MatchStrategy.regex" then nRegex := nRegex + 1
      if name == "Leangrep.Globset.MatchStrategy.requiredExtension" then nReq := nReq + 1
      if name == "Leangrep.Globset.MatchStrategy.component" then nComp := nComp + 1
    check s!"setspec: a set of {globs.size} globs" (globs.size ≥ 500)
    for p in named do
      let got := set.matchesCandidate (Candidate.fromBytes p)
      let want := (Array.range globs.size).filter fun i => globMatchesB globs[i]! p
      pairs := pairs + 1
      hits := hits + want.size
      if got != want then
        bad := bad + 1
        if bad ≤ 3 then fail "setspec" s!"path {p.toList}: got {got.size} indices, want {want.size}"
  check s!"setspec: {pairs} (set, path) pairs, {hits} matching, {bad} wrong" (pairs ≥ 600 && hits ≥ 10000 && bad == 0)
  check s!"setspec: {kinds.size} strategies met" (kinds.size ≥ 8)
  -- P13.54: the three strategies that run a glob's regex all occur in the sets
  check s!"setspec: regex strategies: {nReq} requiredExtension, {nComp} component, {nRegex} regex"
    (nReq > 0 && nComp > 0 && nRegex > 0)
  check s!"tables: {tKeys} keys, {tFiled} globs filed" (tKeys ≥ 100 && tFiled ≥ nGlobs)
  IO.println s!"glob: tables (P13.51): {sets} sets, {tKeys} keys of the four maps, {tFiled} (glob, table) fillings checked"
  IO.println s!"glob: strategies (P13.52): {sets} sets, {tStrats} strategies, each the populated kind in Rust's order"
  IO.println s!"glob: setspec: {sets} sets, {nGlobs} globs ({nRegex} of the regex strategy, {nReq} requiredExtension, {nComp} component, {kinds.size} strategies in all), {pairs} (set, path) pairs, {hits} (glob, path) matches, {bad} wrong"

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
  matchTests
  pathutilTests
  libTests
  extractTests
  strategyTests
  prefixSuffixTests
  semanticsTests
  extractorTests
  tokenStrategyTests
  setSpecTests
  goldenTests

end Tests.Glob

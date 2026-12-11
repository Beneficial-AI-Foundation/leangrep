import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.RegexEngine

namespace LeangrepProofs

/-- The regex engine's yes/no check (regex-automata's is_match), built with any settings that have
utf8_empty off and leftmost-first matching, as ripgrep's do, from well-formed patterns in their
parsed form (HIR), answers yes exactly when some pattern, read by its mathematical meaning (with ^,
$ and \b decided as leangrep's look-around matcher decides them), matches inside a valid search
window of the text up to its end that does not require the match to start at its beginning. This
covers its fast lazy DFA as well as its always-available PikeVM, and holds on every working memory
the regex's own unanchored searches create and reuse. leangrep's line search does not run this check
(see line_match_check_correct); leangrep runs it on the regular expressions of globs. It assumes
that the fast substring search (Two-Way) finds the same occurrences as the simple substring search,
and that the C code the compiled program runs in place of the byte and multi-text searches (libc's
memchr, leangrep's Teddy) returns what their Lean definitions return (both checked by tests, not
proved). -/
theorem regex_is_match_correct : LeangrepSpec.regex_is_match_correct := sorry

end LeangrepProofs

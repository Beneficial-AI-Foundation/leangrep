import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.RegexEngine

namespace LeangrepProofs

/-- leangrep's top-level yes/no regular-expression check, built with ripgrep's settings from well-formed
patterns in their parsed form (HIR), answers yes exactly when some pattern, read by its mathematical
meaning (with ^, $ and \b decided as leangrep's look-around matcher decides them), matches inside a
valid search window of the text up to its end that does not require the match to start at its
beginning. This covers its fast lazy DFA as well as its always-available PikeVM, and holds on every
working memory the search's own operations create and reuse. It assumes that the fast substring
search (Two-Way) finds the same occurrences as the simple substring search, and that the C code the
compiled program runs in place of the byte and multi-text searches (libc's memchr, leangrep's Teddy)
returns what their Lean definitions return (both checked by tests, not proved). -/
theorem regex_is_match_correct : LeangrepSpec.regex_is_match_correct := sorry

end LeangrepProofs

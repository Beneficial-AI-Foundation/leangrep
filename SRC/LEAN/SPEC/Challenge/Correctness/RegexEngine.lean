import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.RegexEngine

namespace LeangrepProofs

/-- The regex engine's yes/no check (regex-automata's is_match) answers yes exactly when some pattern,
read by its mathematical meaning, matches inside the search window. ^, $ and \b are decided as
leangrep's own look-around matcher decides them. This covers both of its engines: the fast one (the
lazy DFA) and the one always available (the PikeVM). leangrep runs this check on the regular
expressions of globs, not in its line search (see line_match_check_correct). Holds for: engines
built from well-formed parsed patterns with any settings that have utf8_empty off and leftmost-first
matching, as ripgrep's do; a valid search window of the text up to its end that does not require the
match to start at its beginning; any working memory the regex's own unanchored searches create and
reuse. Assumes (checked by tests, not proved): the fast substring search (Two-Way) finds what the
simple search finds; the C code the program runs for the byte and multi-text searches (libc's
memchr, leangrep's Teddy) returns what their Lean definitions return. -/
theorem regex_is_match_correct : LeangrepSpec.regex_is_match_correct := sorry

end LeangrepProofs

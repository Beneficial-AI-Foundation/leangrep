import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.LineMatching

namespace LeangrepProofs

/-- When leangrep looks for the next line that could match, from a position in a block of text, it never
fails with an error, and its answer is right: "no match" means the pattern matches nowhere from that
position on; a confirmed match gives the end of a match that starts where the leftmost match starts;
a candidate position means that no match starting before it has a line terminator (or a byte the
matcher lists as never part of a match) between its start and the candidate, so no matching line is
skipped. The batched scan the searcher runs (with its fast paths) gives the same answers as this
search made one line at a time. Holds for: a matcher built from a well-formed parsed pattern (see
matcher_built_from_patterns); text whose size fits the computer's address range; any working memory
the matcher's own searches create and reuse. Assumes (checked by tests, not proved): the fast
substring search (Two-Way) finds what the simple search finds; the C code the program runs for the
byte and multi-text searches (libc's memchr, leangrep's Teddy) returns what their Lean definitions
return. -/
theorem candidate_line_search_correct : LeangrepSpec.candidate_line_search_correct := sorry

/-- When leangrep checks whether a line matches (for its yes/no answers and its shortest-match search),
it never fails with an error: it says "no match" exactly when the pattern matches nowhere in the
text from the given position on, and otherwise gives the end of a match inside the text that starts
where the leftmost match starts (which of that match's possible ends is not specified). Holds for: a
matcher built from a well-formed parsed pattern (see matcher_built_from_patterns); text whose size
fits the computer's address range; any working memory the matcher's own searches create and reuse.
Assumes (checked by tests, not proved): the fast substring search (Two-Way) finds what the simple
search finds; the C code the program runs for the byte and multi-text searches (libc's memchr,
leangrep's Teddy) returns what their Lean definitions return. -/
theorem line_match_check_correct : LeangrepSpec.line_match_check_correct := sorry

/-- When leangrep turns your patterns into a matcher, the matcher is built from the parsed form of your
patterns, which is what the other specs give a meaning to. The line terminator is removed from what
that form can match (as ripgrep does), and the form is wrapped for -x or -w when asked. The search
engine is built from it with ripgrep's settings. The shortcut search, if there is one, looks for
fixed texts that every match contains. No match contains the line terminator, or a byte the matcher
lists as never part of a match. Assumes (checked by tests, not proved): the translator gives a
well-formed parsed form for your patterns. It does not for a negated class whose ranges meet at the
surrogate gap, such as [^\x{D7FF}\x{E000}], which this guarantee does not cover. Not proved: that
the parser and translator give the right parsed form for the pattern text, and that the -x and -w
wrappings mean whole line and whole word (tested against Rust's regex crates and ripgrep); that
several patterns (-e, -f), joined into one text as ripgrep does, each keep their meaning (they do
not when a pattern closes its group and sets a flag: with -e 'a)(?x)(?:' -e 'c d' the second matches
"cd", in ripgrep too); that -x and -w ask for these wrappings and that leangrep searches with this
matcher (read from the code). With the benchmarking variable LEANGREP_NO_INNER_LITERALS set,
leangrep searches with the same matcher minus its shortcut search, which meets every condition above
too. -/
theorem matcher_built_from_patterns : LeangrepSpec.matcher_built_from_patterns := sorry

end LeangrepProofs

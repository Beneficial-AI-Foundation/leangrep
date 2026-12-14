import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.IgnoreRules

namespace LeangrepProofs

/-- For the rules of a .gitignore file that leangrep has built with one glob for each rule (adding the
file's lines one by one adds one of each; that is read from the code, not proved), the rule that
decides whether a path is ignored is the last rule whose glob matches the path and that applies to
this kind of entry (a directory-only rule is skipped for a file); a deciding "!" rule makes this
file's answer a whitelist, and no such rule means this file has no answer. The path is relative to the file's directory and has a file name (or is empty). For
globs checked through their regular expression, this assumes that regular expression decides what the
glob matches (checked by tests, not proved). Turning a .gitignore line into its glob (anchoring a
leading "/", adding "**/" to a pattern without "/", a trailing "/" for directories only) is tested,
not proved. -/
theorem gitignore_matching_rule_decides : LeangrepSpec.gitignore_matching_rule_decides := sorry

/-- leangrep decides whether a path is ignored by combining its three sources of ignore rules this way:
an answer from the overrides (--glob and the like), when they give one, decides alone; otherwise an
ignore from the ignore files wins, then an ignore from the file types (--type), then a whitelist
from the file types, then a whitelist from the ignore files. A leading ./ is removed from the path
first. When none of the three answers, a hidden file is ignored unless --hidden is given (the check
the directory walk makes on each entry). What each source answers on its own (for the ignore files:
which files apply, from the directory and its parents, and in which order) is tested, not proved. -/
theorem ignore_sources_combine : LeangrepSpec.ignore_sources_combine := sorry

end LeangrepProofs

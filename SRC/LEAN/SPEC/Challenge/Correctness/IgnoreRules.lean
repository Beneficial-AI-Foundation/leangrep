import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.IgnoreRules

namespace LeangrepProofs

/-- In one .gitignore file, the rule that decides whether a path is ignored is the last rule whose glob
matches the path and that applies to this kind of entry (a directory-only rule is skipped for a
file). If that rule starts with "!", the file's answer is a whitelist. If no rule decides, the file
has no answer. Holds for: a file built with one glob for each rule (adding its lines one by one adds
one of each: read from the code, not proved); a path relative to the file's directory that has a
file name, or is empty. Assumes (checked by tests, not proved): for globs checked through a regular
expression, that expression decides what the glob matches. Not proved: turning a .gitignore line
into its glob (a leading "/" anchors it, "**/" is added to a pattern without "/", a trailing "/"
means directories only), which is tested. -/
theorem gitignore_matching_rule_decides : LeangrepSpec.gitignore_matching_rule_decides := sorry

/-- leangrep decides whether a path is ignored from three sources of rules, in this order. An answer
from the overrides (--glob and the like) decides alone. Otherwise an ignore from the ignore files
wins, then an ignore from the file types (--type), then a whitelist from the file types, then a
whitelist from the ignore files. If none of them answers, a hidden file is ignored unless --hidden
is given (the check the directory walk makes on each entry). A leading ./ is removed from the path
first. Not proved: what each source answers on its own (for the ignore files: which files apply,
from the directory and its parents, and in which order), which is tested. -/
theorem ignore_sources_combine : LeangrepSpec.ignore_sources_combine := sorry

end LeangrepProofs

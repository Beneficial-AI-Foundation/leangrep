import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.Globs

namespace LeangrepProofs

/-- A set of globs leangrep has built reports exactly the globs whose parsed form matches the path, in
increasing order, without repeats. Holds for: a path that has a file name, or is empty. Assumes
(checked by tests, not proved): for the globs checked through a regular expression, that expression
decides what its glob matches. Not proved: turning glob text (--glob, --type, a .gitignore line)
into its parsed form (tested). -/
theorem glob_set_matches_exactly : LeangrepSpec.glob_set_matches_exactly := sorry

end LeangrepProofs

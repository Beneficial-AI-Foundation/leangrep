import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.Globs

namespace LeangrepProofs

/-- For a set of globs leangrep has built, and a path that has a file name (or is empty), the set
reports exactly the globs whose parsed form matches the path, in increasing order without repeats.
For the globs of the set checked through their regular expression, this assumes that each one's
regular expression decides what its glob matches (checked by tests, not proved). Turning glob text
(--glob, --type, a .gitignore line) into its parsed form is tested, not proved. -/
theorem glob_set_matches_exactly : LeangrepSpec.glob_set_matches_exactly := sorry

end LeangrepProofs

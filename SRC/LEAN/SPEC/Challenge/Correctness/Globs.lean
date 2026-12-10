import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.Globs

namespace LeangrepProofs

/-- For a set of globs leangrep has built, and a path that has a file name (or is empty), the set
reports exactly the globs that match the path, in increasing order without repeats. For globs
checked through their regular expression, this assumes that regular expression decides what the glob
matches (checked by tests, not proved). -/
theorem glob_set_matches_exactly : LeangrepSpec.glob_set_matches_exactly := sorry

end LeangrepProofs

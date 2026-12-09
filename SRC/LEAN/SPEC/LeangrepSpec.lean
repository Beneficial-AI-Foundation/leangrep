import SPEC.LeangrepSpec.Defs
import SPEC.LeangrepSpec.SECONDARY_SPECS.ByteSearch
import SPEC.LeangrepSpec.SECONDARY_SPECS.Globs
import SPEC.LeangrepSpec.SECONDARY_SPECS.IgnoreRules
import SPEC.LeangrepSpec.SECONDARY_SPECS.Lines
import SPEC.LeangrepSpec.SECONDARY_SPECS.LiteralShortcuts
import SPEC.LeangrepSpec.SECONDARY_SPECS.RegexEngine
import SPEC.LeangrepSpec.SECONDARY_SPECS.RegexMeaning
import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.Globs
import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.IgnoreRules
import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.LineMatching
import SPEC.LeangrepSpec.SPECS_FOR_HUMANS.Correctness.RegexEngine

/-!
# LeangrepSpec

The named guarantees of leangrep (CLAUDE.md "VeriApps conventions"): PRIMARY specs under
`SPECS_FOR_HUMANS/<Category>/`, SECONDARY specs under `SECONDARY_SPECS/`, and the definitions
the statements need under `Defs/`. Their proofs are `LeangrepProofs.<name>` (`PROOF/LeangrepProofs/Specs/`).
-/

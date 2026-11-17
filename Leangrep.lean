import Leangrep.Memchr
import Leangrep.Bstr.Utf8
import Leangrep.Bstr.ByteSlice
import Leangrep.Bstr.Escape

/-!
Root of the `Leangrep` library: a port of ripgrep to Lean 4.

Import every finished module here so `lake build` checks it. The module layout
mirrors ripgrep's crates; see CLAUDE.md and PORT_MAP.md.
-/

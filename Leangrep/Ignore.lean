/-!
Port of `ripgrep/crates/ignore/src/lib.rs`: the crate's `Error` and `Match` types.

Deliberate differences from Rust:
- `Error.io` holds the I/O error's message instead of a `std::io::Error` (as `SinkError` does,
  D-005): stderr text is not compared (D-015), and `is_io` only needs the constructor.
  So `io_error` and `into_io_error` become `ioError`, which returns that message.
- Paths are `String` (D-008).
- `PartialErrorBuilder` is an array of errors with the same methods.
- Not here yet: `from_walkdir`, added with the walker (P8.5).
-/
namespace Leangrep.Ignore

/-- An error from parsing ignore files, building matchers, or walking a directory. -/
inductive Error where
  /-- Several "soft" errors: adding an ignore file partially succeeded. -/
  | «partial» (errs : Array Error)
  | withLineNumber (line : Nat) (err : Error)
  | withPath (path : String) (err : Error)
  /-- The depth in the walk at which the error happened. -/
  | withDepth (depth : Nat) (err : Error)
  /-- A symbolic link points to an ancestor directory. -/
  | loop (ancestor child : String)
  /-- An I/O error, as its message. -/
  | io (msg : String)
  /-- A glob failed to parse. `glob` is the glob as the user wrote it, when known. -/
  | glob (glob : Option String) (err : String)
  | unrecognizedFileType (name : String)
  /-- A file type definition that is not `name:glob` or `name:include:names`. -/
  | invalidDefinition
  deriving BEq, Repr, Inhabited

namespace Error

/-- Is this a partial error? -/
partial def isPartial : Error → Bool
  | .partial _ => true
  | .withLineNumber _ e | .withPath _ e | .withDepth _ e => e.isPartial
  | _ => false

/-- Is this exclusively an I/O error? -/
partial def isIo : Error → Bool
  | .partial errs => errs.size == 1 && errs[0]!.isIo
  | .withLineNumber _ e | .withPath _ e | .withDepth _ e => e.isIo
  | .io _ => true
  | .loop .. | .glob .. | .unrecognizedFileType _ | .invalidDefinition => false

/-- `io_error`: the I/O error's message, if this is one. -/
partial def ioError : Error → Option String
  | .partial errs => if errs.size == 1 then errs[0]!.ioError else none
  | .withLineNumber _ e | .withPath _ e | .withDepth _ e => e.ioError
  | .io msg => some msg
  | .loop .. | .glob .. | .unrecognizedFileType _ | .invalidDefinition => none

/-- The depth in the walk at which the error happened, if it came from a walk. -/
partial def depth : Error → Option Nat
  | .withPath _ e => e.depth
  | .withDepth d _ => some d
  | _ => none

/-- `tagged`: tag with a line number, and with the path unless it is empty. Rust's
`with_path` and `with_depth` are the constructors `withPath` and `withDepth`. -/
def tagged (e : Error) (path : String) (lineno : Nat) : Error :=
  let errline := Error.withLineNumber lineno e
  if path.isEmpty then errline else .withPath path errline

/-- `Display`. -/
protected partial def toString : Error → String
  | .partial errs => "\n".intercalate (errs.map Error.toString).toList
  | .withLineNumber line e => s!"line {line}: {e.toString}"
  | .withPath path e => s!"{path}: {e.toString}"
  | .withDepth _ e => e.toString
  | .loop ancestor child => s!"File system loop found: {child} points to an ancestor {ancestor}"
  | .io msg => msg
  | .glob none err => err
  | .glob (some g) err => s!"error parsing glob '{g}': {err}"
  | .unrecognizedFileType ty => s!"unrecognized file type: {ty}"
  | .invalidDefinition => "invalid definition (format is type:glob, e.g., html:*.html)"

instance : ToString Error := ⟨Error.toString⟩

end Error

/-- `PartialErrorBuilder`: errors collected while adding ignore files. -/
abbrev PartialErrorBuilder := Array Error

namespace PartialErrorBuilder

/-- `push_ignore_io`: keep the error unless it is only an I/O error. -/
def pushIgnoreIo (errs : PartialErrorBuilder) (err : Error) : PartialErrorBuilder :=
  if err.isIo then errs else errs.push err

def maybePush (errs : PartialErrorBuilder) : Option Error → PartialErrorBuilder
  | some err => errs.push err
  | none => errs

def maybePushIgnoreIo (errs : PartialErrorBuilder) : Option Error → PartialErrorBuilder
  | some err => errs.pushIgnoreIo err
  | none => errs

/-- `into_error_option`: none, the one error, or a `partial` error. -/
def intoErrorOption (errs : PartialErrorBuilder) : Option Error :=
  if errs.isEmpty then none
  else if errs.size == 1 then errs[0]?
  else some (.partial errs)

end PartialErrorBuilder

/-- The result of matching a path against globs. `T` says which glob matched. -/
inductive Match (T : Type) where
  /-- No glob matched. -/
  | none
  /-- The highest-precedence glob that matched says to ignore the path. -/
  | ignore (t : T)
  /-- The highest-precedence glob that matched says to keep the path. -/
  | whitelist (t : T)
  deriving BEq, Repr, Inhabited

namespace Match

def isNone : Match T → Bool
  | .none => true
  | .ignore _ | .whitelist _ => false

def isIgnore : Match T → Bool
  | .ignore _ => true
  | .none | .whitelist _ => false

def isWhitelist : Match T → Bool
  | .whitelist _ => true
  | .none | .ignore _ => false

/-- Swap ignore and whitelist; `none` stays. -/
def invert : Match T → Match T
  | .none => .none
  | .ignore t => .whitelist t
  | .whitelist t => .ignore t

/-- The value inside, if any. -/
def inner : Match T → Option T
  | .none => .none
  | .ignore t | .whitelist t => some t

def map (f : T → U) : Match T → Match U
  | .none => .none
  | .ignore t => .ignore (f t)
  | .whitelist t => .whitelist (f t)

/-- This match unless it is `none`, else `other`. -/
def or (m other : Match T) : Match T :=
  if m.isNone then other else m

end Match

end Leangrep.Ignore

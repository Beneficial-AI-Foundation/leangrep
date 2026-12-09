/-!
Port of `ripgrep/crates/core/messages.rs`: whether messages and ignore-file messages are
printed, and whether an error happened (which makes the exit code 2).

Deliberate differences from the Rust:

- The three `static AtomicBool`s are `IO.Ref`s created at initialisation; the macros
  (`eprintln_locked!`, `message!`, `err_message!`, `ignore_message!`) are functions taking the
  formatted message.
- `eprintln_locked!` does not lock stdout (the port is single-threaded) and ignores a failed
  write to stderr, where Rust exits with 0 (broken pipe) or 2.
-/
namespace Leangrep.Core.Messages

/- The three flags are what `initialize x : IO.Ref Bool ← IO.mkRef false` declares, written out
(an `@[init]` opaque and its init action): the Lean Comparator of the VeriApps certificate parses
every command and does not classify `initialize`. -/
private def mkFlag : IO (IO.Ref Bool) := IO.mkRef false
@[init mkFlag] opaque messagesRef : IO.Ref Bool
@[init mkFlag] opaque ignoreMessagesRef : IO.Ref Bool
@[init mkFlag] opaque erroredRef : IO.Ref Bool

/-- `eprintln_locked!`: `rg: ` and the message on stderr. -/
def eprintlnLocked (msg : String) : IO Unit := do
  let stderr ← IO.getStderr
  try
    stderr.putStr s!"rg: {msg}\n"
    stderr.flush
  catch _ => pure ()

def messages : IO Bool := messagesRef.get
def setMessages (yes : Bool) : IO Unit := messagesRef.set yes
def ignoreMessages : IO Bool := ignoreMessagesRef.get
def setIgnoreMessages (yes : Bool) : IO Unit := ignoreMessagesRef.set yes
def errored : IO Bool := erroredRef.get
def setErrored : IO Unit := erroredRef.set true

/-- `message!`: printed unless `--no-messages`. -/
def message (msg : String) : IO Unit := do
  if ← messages then eprintlnLocked msg

/-- `err_message!`: a message that also makes the exit code 2. -/
def errMessage (msg : String) : IO Unit := do
  setErrored
  message msg

/-- `ignore_message!`: a message about ignore files, unless `--no-ignore-messages`. -/
def ignoreMessage (msg : String) : IO Unit := do
  if (← messages) && (← ignoreMessages) then eprintlnLocked msg

end Leangrep.Core.Messages

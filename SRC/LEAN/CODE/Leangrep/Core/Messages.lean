/-!
Port of `ripgrep/crates/core/messages.rs`: whether messages and ignore-file messages are
printed, and whether an error happened (which makes the exit code 2).

Deliberate differences from the Rust:

- The three `static AtomicBool`s are `IO.Ref`s created at initialisation; the macros
  (`eprintln_locked!`, `message!`, `err_message!`, `ignore_message!`) are functions taking the
  formatted message.
- `eprintln_locked!` does not lock stdout (the port is single-threaded) and ignores a failed
  write to stderr, where Rust exits with 0 (broken pipe) or 2.
- Every line starts with `leangrep: `, where Rust writes `rg: ` (A-93: the Linux test report of
  2026-12-09; D-015 compares no stderr text).
-/
namespace Leangrep.Core.Messages

initialize messagesRef : IO.Ref Bool ← IO.mkRef false
initialize ignoreMessagesRef : IO.Ref Bool ← IO.mkRef false
initialize erroredRef : IO.Ref Bool ← IO.mkRef false

/-- `eprintln_locked!`: `leangrep: ` and the message on stderr. -/
def eprintlnLocked (msg : String) : IO Unit := do
  let stderr ← IO.getStderr
  try
    stderr.putStr s!"leangrep: {msg}\n"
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

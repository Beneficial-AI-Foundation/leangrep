/-!
Port of `lexopt-0.3.2/src/lib.rs`: the command-line lexer ripgrep's `flags/parse.rs` uses.

Deliberate differences from the Rust:

- Arguments and values are `String`, not `OsString` (D-008), so the Unix byte path and the
  lossy-decoding paths are gone: a short-option chain is held as its `Array Char` and `pos`
  counts characters, not bytes. `pos > 1` (at least one option after the `-`) means the same.
- `&mut self` methods take the parser and return the new one beside the result. An error does
  not roll the parser back, exactly as in Rust.
- `ValuesIter` borrows the parser in Rust; here its `next` takes and returns the parser.
- Not ported (ripgrep uses none of them): `from_env`, `from_iter`, `bin_name`, `raw_args`,
  `try_raw_args`, `ValueExt`, and the error variants only they produce (`ParsingFailed`,
  `NonUnicodeValue`, `Custom`).
-/
namespace Leangrep.Lexopt

/-- Where the parser is inside the arguments. -/
inductive State where
  | none
  /-- `--option=value` was seen and `value` has not been taken. -/
  | pendingValue (value : String)
  /-- Inside a `-abc` chain: the whole argument and the index of the next character. -/
  | shorts (arg : Array Char) (pos : Nat)
  /-- After `--`. -/
  | finishedOpts
  deriving Repr, Inhabited

inductive LastOption where
  | none
  | short (ch : Char)
  | long (option : String)
  deriving Repr, Inhabited

/-- A command-line argument found by `Parser.next`. -/
inductive Arg where
  | short (ch : Char)
  | long (name : String)
  | value (value : String)
  deriving Repr, BEq, Inhabited

inductive Error where
  | missingValue (option : Option String)
  | unexpectedOption (option : String)
  | unexpectedArgument (value : String)
  | unexpectedValue (option : String) (value : String)
  deriving Repr, BEq, Inhabited

/-- Rust's `{:?}` of a string. -- ponytail: escapes only `"`, `\` and ASCII controls; Rust also
escapes non-printable and grapheme-extending code points as `\u{..}`. Only error text uses it,
and D-015 compares no error text. -/
def debugString (s : String) : String :=
  let esc (c : Char) : String :=
    match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | '\x00' => "\\0"
    | c => if c.toNat < 0x20 || c.toNat == 0x7f then s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"
           else c.toString
  "\"" ++ String.join (s.toList.map esc) ++ "\""

def Error.toString : Error → String
  | .missingValue none => "missing argument"
  | .missingValue (some option) => s!"missing argument for option '{option}'"
  | .unexpectedOption option => s!"invalid option '{option}'"
  | .unexpectedArgument value => s!"unexpected argument {debugString value}"
  | .unexpectedValue option value =>
    s!"unexpected argument for option '{option}': {debugString value}"

instance : ToString Error := ⟨Error.toString⟩

structure Parser where
  source : List String
  state : State := .none
  lastOption : LastOption := .none
  shortEquals : Bool := true
  deriving Repr, Inhabited

namespace Parser

def formatLastOption (p : Parser) : Option String :=
  match p.lastOption with
  | .none => none
  | .short ch => some s!"-{ch}"
  | .long option => some option

def hasPending (p : Parser) : Bool :=
  match p.state with
  | .none | .finishedOpts => false
  | .pendingValue _ => true
  | .shorts arg pos => pos < arg.size

/-- `raw_optional_value`: the value attached to the current option, and whether it was
attached with `=`. -/
def rawOptionalValue (p : Parser) : Option (String × Bool) × Parser :=
  match p.state with
  | .pendingValue value => (some (value, true), { p with state := .none })
  | .shorts arg pos =>
    let p := { p with state := .none }
    if pos ≥ arg.size then (none, p)
    else
      let eq := arg[pos]! == '=' && p.shortEquals
      let pos := if eq then pos + 1 else pos
      (some (String.ofList (arg.toList.drop pos), eq), p)
  | .finishedOpts => (none, p)
  | .none => (none, p)

def optionalValue (p : Parser) : Option String × Parser :=
  let (v, p) := p.rawOptionalValue
  (v.map (·.1), p)

def setLong (p : Parser) (option : String) : Arg × Parser :=
  (.long (String.ofList (option.toList.drop 2)), { p with lastOption := .long option })

/-- `next`: the next option or positional argument, `none` at the end. -/
def next (p : Parser) : Except Error (Option Arg) × Parser :=
  match p.state with
  | .pendingValue value =>
    -- Last time we got `--long=value`, and `value` hasn't been used.
    let p := { p with state := .none }
    -- Rust `expect`s here: only a long option leaves a pending value.
    let option := p.formatLastOption.getD ""
    (.error (.unexpectedValue option value), p)
  | .shorts arg pos =>
    if h : pos < arg.size then
      let ch := arg[pos]
      if ch == '=' && pos > 1 && p.shortEquals then
        let option := p.formatLastOption.getD ""
        let (value, p) := p.optionalValue
        (.error (.unexpectedValue option (value.getD "")), p)
      else
        (.ok (some (.short ch)), { p with state := .shorts arg (pos + 1), lastOption := .short ch })
    else
      fromSource { p with state := .none }
  | .finishedOpts =>
    match p.source with
    | [] => (.ok none, p)
    | a :: rest => (.ok (some (.value a)), { p with source := rest })
  | .none => fromSource p
termination_by (p.source.length, 1)
where
  fromSource (p : Parser) : Except Error (Option Arg) × Parser :=
    match h : p.source with
    | [] => (.ok none, p)
    | arg :: rest =>
      let p := { p with source := rest }
      if arg == "--" then next { p with state := .finishedOpts }
      else if arg.startsWith "--" then
        let cs := arg.toList
        match cs.idxOf? '=' with
        | some ind =>
          let p := { p with state := .pendingValue (String.ofList (cs.drop (ind + 1))) }
          let (a, p) := p.setLong (String.ofList (cs.take ind))
          (.ok (some a), p)
        | none =>
          let (a, p) := p.setLong arg
          (.ok (some a), p)
      else if arg.length > 1 && arg.startsWith "-" then
        next { p with state := .shorts arg.toList.toArray 1 }
      else (.ok (some (.value arg)), p)
  termination_by (p.source.length, 0)
  decreasing_by all_goals (simp only [h, List.length_cons]; apply Prod.Lex.left; omega)

/-- `value`: the option's value, attached or the next argument, whatever it looks like. -/
def value (p : Parser) : Except Error String × Parser :=
  match p.optionalValue with
  | (some v, p) => (.ok v, p)
  | (none, p) =>
    match p.source with
    | v :: rest => (.ok v, { p with source := rest })
    | [] => (.error (.missingValue p.formatLastOption), p)

def nextIsNormal (p : Parser) : Bool :=
  match p.source with
  | [] => false
  | arg :: _ =>
    match p.state with
    | .finishedOpts => true
    | _ => arg == "-" || !arg.startsWith "-"

def nextIfNormal (p : Parser) : Option String × Parser :=
  match p.source with
  | v :: rest => if p.nextIsNormal then (some v, { p with source := rest }) else (none, p)
  | [] => (none, p)

def fromArgs (args : List String) : Parser := { source := args }

def setShortEquals (p : Parser) (on : Bool) : Parser := { p with shortEquals := on }

end Parser

/-- `Arg::unexpected`. -/
def Arg.unexpected : Arg → Error
  | .short ch => .unexpectedOption s!"-{ch}"
  | .long name => .unexpectedOption s!"--{name}"
  | .value v => .unexpectedArgument v

/-- `ValuesIter`. `done` is Rust's `parser: None`. -/
structure ValuesIter where
  tookFirst : Bool := false
  done : Bool := false
  deriving Repr

/-- `values`: an iterator over the option's values, up to the next argument that looks like an
option. Takes nothing from the parser until the iterator runs. -/
def Parser.values (p : Parser) : Except Error ValuesIter :=
  if p.hasPending || p.nextIsNormal then .ok {}
  else .error (.missingValue p.formatLastOption)

def ValuesIter.next (it : ValuesIter) (p : Parser) : Option String × ValuesIter × Parser :=
  if it.done then (none, it, p)
  else if it.tookFirst then
    let (v, p) := p.nextIfNormal
    (v, it, p)
  else
    match p.rawOptionalValue with
    | (some (v, hadEqSign), p) => (some v, { tookFirst := true, done := hadEqSign }, p)
    | (none, p) =>
      let (v, p) := p.nextIfNormal
      (v, { it with tookFirst := true }, p)

/-- What `ValuesIter.next` uses up: the arguments left, and the first value while it is not
taken. Each value it gives makes this smaller (`ValuesIter.next_weight_lt`), which is why
`collect` ends. -/
private def ValuesIter.weight (it : ValuesIter) (p : Parser) : Nat :=
  p.source.length + (if it.tookFirst then 0 else 1)

private theorem Parser.nextIfNormal_some {p p' : Parser} {v : String}
    (h : p.nextIfNormal = (some v, p')) : p'.source.length < p.source.length := by
  unfold Parser.nextIfNormal at h
  split at h
  · rename_i w rest hs
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp [hs]
    · simp at h
  · simp at h

private theorem Parser.rawOptionalValue_source (p : Parser) :
    (p.rawOptionalValue).2.source = p.source := by
  unfold Parser.rawOptionalValue
  split
  · rfl
  · split <;> rfl
  · rfl
  · rfl

private theorem ValuesIter.next_weight_lt {it it' : ValuesIter} {p p' : Parser} {v : String}
    (h : it.next p = (some v, it', p')) : it'.weight p' < it.weight p := by
  unfold ValuesIter.next at h
  unfold ValuesIter.weight
  split at h
  · simp at h
  · split at h
    · rename_i htook
      generalize hn : p.nextIfNormal = r at h
      obtain ⟨w, q⟩ := r
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := Parser.nextIfNormal_some hn
      simp [htook]; omega
    · rename_i htook
      have hs := Parser.rawOptionalValue_source p
      generalize hr : p.rawOptionalValue = r at h hs
      obtain ⟨o, q⟩ := r
      cases o with
      | some vh =>
        obtain ⟨w, e⟩ := vh
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        simp only at hs
        simp [htook, hs]
      | none =>
        simp only at h
        generalize hn : q.nextIfNormal = r at h
        obtain ⟨w, q'⟩ := r
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := Parser.nextIfNormal_some hn
        simp only at hs
        rw [hs] at this
        simp [htook]; omega

/-- Every remaining value (`iter.by_ref().collect()`). -/
def ValuesIter.collect (it : ValuesIter) (p : Parser) :
    Array String × ValuesIter × Parser :=
  go it p #[]
where
  go (it : ValuesIter) (p : Parser) (acc : Array String) : Array String × ValuesIter × Parser :=
    match _h : it.next p with
    | (some v, it', p') => go it' p' (acc.push v)
    | (none, it', p') => (acc, it', p')
  termination_by it.weight p
  decreasing_by exact ValuesIter.next_weight_lt _h

end Leangrep.Lexopt

import CODE.Leangrep.RegexAutomata.Dfa.Regex
import CODE.Leangrep.RegexAutomata.Meta.Regex

/-!
P12.12's experiment (not part of the port, not tested): for each pattern, build rg's forward
dense DFA (`meta/wrappers.rs`: size limit 1 MiB / 4, 1,000 NFA states) and its reverse DFA
(1 MiB / 2), time the builds, then run a forward half search over a file from each match end
with the DFA and with the PikeVM (`meta::Regex.searchHalf`), checking that both give the same
matches. usage: `dfa_probe [-u] FILE PATTERN...` (use `[\s--\n]` for `\s`: rg removes `\n` from it).
-/
open Leangrep.RegexAutomata Leangrep.RegexAutomata.Dfa

def now : IO Float := do return (← IO.monoNanosNow).toFloat / 1e9

def cfg (limit : Option Nat) (rev : Bool) : Dense.Config :=
  { startsForEachPattern := some true, byteClasses := some true, unicodeWordBoundary := some true,
    specializeStartStates := some false, determinizeSizeLimit := some limit,
    dfaSizeLimit := some limit,
    startKind := if rev then some .anchored else none,
    matchKind := if rev then some .all else none }

/-- The ends of successive matches found by `step` (one half search from the previous end). -/
partial def loop (step : Input → Option Nat) (hay : ByteArray) (pos : Nat) (acc : Nat × Nat) :
    Nat × Nat :=
  if pos > hay.size then acc else
  match step ((Input.new hay).setRange pos hay.size) with
  | none => acc
  | some e => loop step hay (if e == pos then e + 1 else e) (acc.1 + 1, acc.2 + e)

def probe (fl rl : Option Nat) (hay : ByteArray) (pat : String) : IO Unit := do
  IO.println s!"== {pat}"
  let b : Dense.Builder := {}
  let t0 ← now
  let nfa? := (b.thompson.configure { whichCaptures := some .none }).buildMany #[pat]
  match nfa? with
  | .error e => IO.println s!"  NFA error: {repr e |>.pretty}"; return
  | .ok nfa =>
    IO.println s!"  NFA states {nfa.states.size}  (rg's limit 1000)"
    let t1 ← now
    match (b.configure (cfg fl false)).buildFromNfa nfa with
    | .error e => IO.println s!"  forward DFA gives up: {e.toString} ({t1 - t0 |>.toString}+{(← now) - t1 |>.toString} s)"
    | .ok fwd =>
      let t2 ← now
      IO.println s!"  forward DFA: {fwd.stateLen} states, {fwd.memoryUsage} bytes, {fwd.byteClasses.alphabetLen} classes, build {t2 - t1} s"
      match ((b.configure (cfg rl true)).thompson' { reverse := some true }).buildMany #[pat] with
      | .error e => IO.println s!"  reverse DFA gives up: {e.toString}"
      | .ok rev => IO.println s!"  reverse DFA: {rev.stateLen} states, {rev.memoryUsage} bytes"
      -- Distinct states a forward scan of the whole file visits (a lazy DFA builds only these).
      let seen := Id.run do
        let mut seen : Std.HashSet Nat := {}
        let some sid := (Automaton.startStateForward fwd (Input.new hay)).toOption | return seen
        let mut sid := sid
        for b in hay do
          sid := Automaton.nextState fwd sid b
          seen := seen.insert sid.asUsize
        return seen
      IO.println s!"  distinct states visited by a scan of the file: {seen.size}"
      let t3 ← now
      let dres := loop (fun i => match Automaton.trySearchFwd fwd i with
        | .ok (some m) => some m.offset | .ok none => none
        | .error _ => none) hay 0 (0, 0)
      let t4 ← now
      IO.println s!"  DFA forward half searches: {dres.1} matches, checksum {dres.2}, {t4 - t3} s"
      match Meta.Regex.new pat with
      | .error _ => IO.println "  meta build failed"
      | .ok re =>
        let cache := re.createCache
        let t5 ← now
        let pres := loop (fun i => ((re.searchHalfWith i).run' cache).map (·.offset)) hay 0 (0, 0)
        let t6 ← now
        IO.println s!"  PikeVM (meta) half searches: {pres.1} matches, checksum {pres.2}, {t6 - t5} s  {if pres == dres then "same" else "DIFFERENT"}"

def main (args : List String) : IO UInt32 := do
  -- `-u` as the first argument: no size limits.
  let (fl, rl, args) := if args.head! == "-u" then (none, none, args.tail!) else (some 262144, some 524288, args)
  let hay ← IO.FS.readBinFile args.head!
  for p in args.tail! do probe fl rl hay p
  return 0

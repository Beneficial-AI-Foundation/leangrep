import CODE.Leangrep.RegexSyntax.Parser
import CODE.Leangrep.RegexAutomata.Util.Syntax
import CODE.Leangrep.RegexSyntax.Utf8
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Builder
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Map

/-!
Port of `regex-automata-0.4.15/src/nfa/thompson/compiler.rs`: `Config`, `WhichCaptures` and
`Compiler`, which compiles HIRs to a Thompson NFA with Thompson's construction, plus
`NFA::new`, `NFA::new_many`, `NFA::config` and `NFA::compiler` from `nfa.rs`.

Deliberate differences from Rust:
- No `shrink` option: the port always compiles as `shrink(false)`, which is what `meta` sets
  (`meta/strategy.rs:466`), so the range trie is not ported (D-024). `reverse` is ported.
- The leaf compilers that depend on the direction (`cConcat`, `cLook`, `cUnicodeClass`) read
  it from the builder (`Builder.getReverse`), which `compile` sets from `Config.reverse` as
  Rust does, instead of from the compiler's configuration: the two are always equal.
- `Config`'s setters are its fields, each an `Option` as in Rust (`{ c with utf8 := some
  false }`); the getters apply the defaults, and `overwrite` merges as in Rust. The deprecated
  `captures`/`get_captures` are not ported. `unanchoredPrefix` exists only in Rust's test
  builds; here it is an ordinary field, for the same tests.
- `Compiler` holds the regex-syntax `Parser` options and the `Config`. The builder is the state
  of `BuilderM` (Rust: a `RefCell`), so a compilation starts from a new builder. The compiler
  methods that need the configuration take the compiler; the others are plain `BuilderM`
  actions. Rust's one-line wrappers around builder methods (`patch`, `add_empty`, ...) are
  the `Builder` calls themselves.
- `c_alt_iter` takes an array of not-yet-run compilations, run in order: the same order of
  state creation as Rust's lazy iterator. `c_concat` takes a length and a function from the
  index to the compilation, so nothing as long as the iterator is ever built: `a{4294967295}`
  must stop at the size limit after the copies that fit, as in Rust (P10R.5).
- `syntax` sets `parser` from a `SyntaxConfig` (`Util/Syntax.lean`).
- Order: the leaf compilers (with the `Utf8Compiler`, which Rust puts after `Compiler`) come
  before the recursive `c` and its helpers, and `compile` and the public `build*` functions
  last, since Lean needs a definition before its use.
- The `Utf8Compiler` starts each class from a new `Utf8BoundedMap`, and
  `cUnicodeClassReverseWithSuffix` from a new `Utf8SuffixMap`, instead of clearing one kept in
  the `Compiler` (`Map.lean`); a cleared map and a new one hold no entries alike.
- Not ported: the `debug!` log lines, and the `Utf8Compiler`'s `assert!`s (each sequence sorts
  after the last, which `Utf8Sequences` over sorted class ranges guarantees).
- Both class compilers read a range's sequences from `Utf8Sequences.toArrayFast` (P18.5a), which
  is `toArray` (`toArrayFast_eq`, `LeangrepProofs/RegexSyntax/Utf8.lean`).
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open RegexSyntax (Hir Parser)
open RegexSyntax.Utf8 (Utf8Range Utf8Sequences)
open RegexSyntax.Hir (Look ClassBytes ClassUnicode)
open Util.Look (LookMatcher)

/-- Which capture states to compile. -/
inductive WhichCaptures where
  /-- Every group, implicit (the whole match) and explicit. -/
  | all
  /-- Only each pattern's implicit group 0. -/
  | implicit
  /-- No capture states at all. -/
  | none
  deriving BEq, Repr, Inhabited

namespace WhichCaptures
def isNone : WhichCaptures → Bool
  | .none => true
  | _ => false
def isAny (self : WhichCaptures) : Bool := !self.isNone
end WhichCaptures

/-- The configuration of a Thompson NFA compiler. `none` means "not set": the getters give
the default. -/
structure Config where
  utf8 : Option Bool := none
  nfaSizeLimit : Option (Option Nat) := none
  whichCaptures : Option WhichCaptures := none
  lookMatcher : Option LookMatcher := none
  /-- Compile the `(?s-u:.)*?` prefix of unanchored searches (Rust: test builds only). -/
  unanchoredPrefix : Option Bool := none
  /-- Compile an NFA that matches the reverse of the patterns' language (no captures). -/
  reverse : Option Bool := none
  deriving Inhabited

namespace Config

def new : Config := {}

def getUtf8 (self : Config) : Bool := self.utf8.getD true
def getNfaSizeLimit (self : Config) : Option Nat := self.nfaSizeLimit.getD none
def getWhichCaptures (self : Config) : WhichCaptures := self.whichCaptures.getD .all
def getLookMatcher (self : Config) : LookMatcher := self.lookMatcher.getD {}
def getUnanchoredPrefix (self : Config) : Bool := self.unanchoredPrefix.getD true
def getReverse (self : Config) : Bool := self.reverse.getD false

/-- The options set in `o`, and for the others those of `self`. -/
def overwrite (self o : Config) : Config where
  utf8 := o.utf8 <|> self.utf8
  nfaSizeLimit := o.nfaSizeLimit <|> self.nfaSizeLimit
  whichCaptures := o.whichCaptures <|> self.whichCaptures
  lookMatcher := o.lookMatcher <|> self.lookMatcher
  unanchoredPrefix := o.unanchoredPrefix <|> self.unanchoredPrefix
  reverse := o.reverse <|> self.reverse

end Config

/-- Compiles HIRs, or patterns through the parser, to a Thompson NFA. -/
structure Compiler where
  parser : Parser := {}
  config : Config := {}
  deriving Inhabited

namespace Compiler

def new : Compiler := {}

/-- Apply the options set in `config`. -/
def configure (self : Compiler) (config : Config) : Compiler :=
  { self with config := self.config.overwrite config }

/-- Apply the parser options in `config`. -/
def «syntax» (self : Compiler) (config : SyntaxConfig) : Compiler :=
  { self with parser := config.apply self.parser }

/-! ### The leaf compilers -/

/-- Is the NFA being compiled a reverse one? -/
def isReverse : BuilderM Bool := return (← get).getReverse

/-- A state with one unconditional epsilon transition; patch its `end` later. -/
def cEmpty : BuilderM ThompsonRef := do
  let id ← Builder.addEmpty
  return { start := id, «end» := id }

/-- A state that never matches. -/
def cFail : BuilderM ThompsonRef := do
  let id ← Builder.addFail
  return { start := id, «end» := id }

/-- A state with one transition on the bytes `start` to `end`. -/
def cRange (start «end» : UInt8) : BuilderM ThompsonRef := do
  let id ← Builder.addRange { start, «end», next := .ZERO }
  return { start := id, «end» := id }

/-- A look-around assertion, reversed in a reverse NFA (Rust: `add_look`). -/
def cLook (look : Look) : BuilderM ThompsonRef := do
  let id ← Builder.addLook .ZERO (if ← isReverse then look.reversed else look)
  return { start := id, «end» := id }

/-- The compilations `it 0` to `it (n - 1)` one after the other, from `it (n - 1)` down in a
reverse NFA; `cEmpty` if `n` is 0. Each is asked for only when the ones before it have run
(Rust: a lazy double-ended iterator). -/
def cConcat (n : Nat) (it : Nat → BuilderM ThompsonRef) : BuilderM ThompsonRef := do
  if n == 0 then return ← cEmpty
  let idx := if ← isReverse then (n - 1 - ·) else id
  let first ← it (idx 0)
  let mut endId := first.end
  for i in [1:n] do
    let compiled ← it (idx i)
    Builder.patch endId compiled.start
    endId := compiled.end
  return { start := first.start, «end» := endId }

/-- An alternation of the compilations, earlier ones preferred; `cFail` if there are none.
The first two are compiled before the union state, the others after it, as in Rust. -/
def cAltIter (it : Array (BuilderM ThompsonRef)) : BuilderM ThompsonRef := do
  let some firstM := it[0]? | cFail
  let first ← firstM
  let some secondM := it[1]? | return first
  let second ← secondM
  let union ← Builder.addUnion #[]
  let endId ← Builder.addEmpty
  Builder.patch union first.start
  Builder.patch first.end endId
  Builder.patch union second.start
  Builder.patch second.end endId
  for m in it[2:] do
    let compiled ← m
    Builder.patch union compiled.start
    Builder.patch compiled.end endId
  return { start := union, «end» := endId }

/-- A byte class as one sparse state (its ranges never overlap, so have no priority); the
empty class is a fail state. -/
def cByteClass (cls : ClassBytes) : BuilderM ThompsonRef := do
  let endId ← Builder.addEmpty
  let trans := cls.ranges.map fun r => { start := r.start, «end» := r.end, next := endId }
  return { start := ← Builder.addSparse trans, «end» := endId }

/-! ### The UTF-8 compiler

Builds an (almost) minimal automaton for lexicographically sorted UTF-8 sequences with
Daciuk's algorithm: the sequences form a trie whose last branch is still open (`uncompiled`,
one node per byte position); a branch is compiled, bottom up, once the next sequence leaves it,
and equal states are shared through a `Utf8BoundedMap`. -/

/-- The last transition of a node, whose target is not known until the node is compiled. -/
structure Utf8LastTransition where
  start : UInt8
  «end» : UInt8
  deriving Inhabited

/-- A node of the open branch. -/
structure Utf8Node where
  trans : Array Transition := #[]
  last : Option Utf8LastTransition := none
  deriving Inhabited

/-- Close the last transition, to `next`. -/
def Utf8Node.setLastTransition (self : Utf8Node) (next : StateID) : Utf8Node :=
  match self.last with
  | some last => { trans := self.trans.push { start := last.start, «end» := last.end, next } }
  | none => self

/-- Rust's `Utf8Compiler` with its `Utf8State` (`compiled`, `uncompiled`) inlined: Rust keeps
the state in the `Compiler` only to reuse its allocations from one class to the next. -/
structure Utf8Compiler where
  compiled : Utf8BoundedMap
  uncompiled : Array Utf8Node
  /-- The state every sequence ends at. -/
  target : StateID

namespace Utf8Compiler

def new : BuilderM Utf8Compiler := do
  let target ← Builder.addEmpty
  return { compiled := .new 10_000, uncompiled := #[{}], target }

/-- The state with transitions `node`: a cached one, or a new sparse state. -/
def compile (self : Utf8Compiler) (node : Array Transition) : BuilderM (StateID × Utf8Compiler) := do
  let hash := self.compiled.hash node
  if let some id := self.compiled.get node hash then return (id, self)
  let id ← Builder.addSparse node
  return (id, { self with compiled := self.compiled.set node hash id })

/-- Remove the deepest node, closing its last transition to `next`. -/
def popFreeze (self : Utf8Compiler) (next : StateID) : Array Transition × Utf8Compiler :=
  ((self.uncompiled.back!.setLastTransition next).trans,
   { self with uncompiled := self.uncompiled.pop })

def topLastFreeze (self : Utf8Compiler) (next : StateID) : Utf8Compiler :=
  let uncompiled := self.uncompiled.modify (self.uncompiled.size - 1) (·.setLastTransition next)
  { self with uncompiled }

/-- Compile the open branch below node `fromIdx`. -/
def compileFrom (self : Utf8Compiler) (fromIdx : Nat) : BuilderM Utf8Compiler := do
  let mut self := self
  let mut next := self.target
  while fromIdx + 1 < self.uncompiled.size do
    let (node, s) := self.popFreeze next
    (next, self) ← s.compile node
  return self.topLastFreeze next

/-- Open a branch for `ranges` below the deepest node. -/
def addSuffix (self : Utf8Compiler) (ranges : Subarray Utf8Range) : Utf8Compiler := Id.run do
  let first := ranges[0]!
  let mut uncompiled := self.uncompiled.modify (self.uncompiled.size - 1)
    fun n => { n with last := some { start := first.start, «end» := first.end } }
  for r in ranges.drop 1 do
    uncompiled := uncompiled.push { last := some { start := r.start, «end» := r.end } }
  return { self with uncompiled }

/-- Add the next sequence, which must sort after every sequence added so far. -/
def add (self : Utf8Compiler) (ranges : Array Utf8Range) : BuilderM Utf8Compiler := do
  let prefixLen := ((ranges.zip self.uncompiled).takeWhile fun (range, node) =>
    node.last.any fun t => t.start == range.start && t.end == range.end).size
  let self ← self.compileFrom prefixLen
  return self.addSuffix ranges[prefixLen:]

/-- The root's transitions, and the compiler without it. -/
def popRoot (self : Utf8Compiler) : Array Transition × Utf8Compiler :=
  (self.uncompiled.back!.trans, { self with uncompiled := self.uncompiled.pop })

def finish (self : Utf8Compiler) : BuilderM ThompsonRef := do
  let self ← self.compileFrom 0
  let (node, self) := self.popRoot
  let (start, self) ← self.compile node
  return { start, «end» := self.target }

end Utf8Compiler

/-- A non-ASCII Unicode class in a reverse NFA, without shrinking: a union with one chain of
range states per UTF-8 sequence, read back to front, where chains share the states of common
suffixes through a `Utf8SuffixMap` (1,000 slots, `compiler.rs:747`). -/
def cUnicodeClassReverseWithSuffix (cls : ClassUnicode) : BuilderM ThompsonRef := do
  let mut cache := Utf8SuffixMap.new 1000
  let union ← Builder.addUnion #[]
  let altEnd ← Builder.addEmpty
  for urng in cls.ranges do
    for seq in (Utf8Sequences.new urng.start urng.end).toArrayFast do
      let mut endId := altEnd
      for brng in seq.asSlice do
        let key : Utf8SuffixKey := { «from» := endId, start := brng.start, «end» := brng.end }
        let hash := cache.hash key
        if let some id := cache.get key hash then
          endId := id
          continue
        let compiled ← cRange brng.start brng.end
        Builder.patch compiled.end endId
        endId := compiled.start
        cache := cache.set key hash endId
      Builder.patch union endId
  return { start := union, «end» := altEnd }

/-- A Unicode class. An ASCII class (the empty one included) is one sparse state, like a byte
class; any other goes through the `Utf8Compiler`, one UTF-8 sequence at a time, or in a reverse
NFA through `cUnicodeClassReverseWithSuffix`. -/
def cUnicodeClass (cls : ClassUnicode) : BuilderM ThompsonRef := do
  if cls.isAscii then
    let endId ← Builder.addEmpty
    let trans := cls.ranges.map fun r =>
      { start := r.start.toNat.toUInt8, «end» := r.end.toNat.toUInt8, next := endId }
    return { start := ← Builder.addSparse trans, «end» := endId }
  else if ← isReverse then
    cUnicodeClassReverseWithSuffix cls
  else
    let mut utf8c ← Utf8Compiler.new
    for rng in cls.ranges do
      for seq in (Utf8Sequences.new rng.start rng.end).toArrayFast do
        utf8c ← utf8c.add seq.asSlice
    utf8c.finish

/-- A literal: its bytes one after the other. -/
def cLiteral (bytes : ByteArray) : BuilderM ThompsonRef :=
  cConcat bytes.size fun i => cRange bytes[i]! bytes[i]!

/-! ### Recursive compilation -/

mutual

/-- Compile any HIR. -/
def c (self : Compiler) (expr : Hir) : BuilderM ThompsonRef :=
  match expr with
  | ⟨.empty, _⟩ => cEmpty
  | ⟨.literal lit, _⟩ => cLiteral lit.bytes
  | ⟨.class (.bytes cls), _⟩ => cByteClass cls
  | ⟨.class (.unicode cls), _⟩ => cUnicodeClass cls
  | ⟨.look look, _⟩ => cLook look
  | ⟨.repetition rep, _⟩ => self.cRepetition rep
  | ⟨.capture ⟨index, name, sub⟩, _⟩ => self.cCap index name sub
  | ⟨.concat subs, _⟩ => cConcat subs.size fun i =>
    -- `cConcat` asks only for `i < subs.size`: the `else` branch is never taken.
    if h : i < subs.size then self.c subs[i] else cEmpty
  | ⟨.alternation subs, _⟩ => self.cAltSlice subs
termination_by (sizeOf expr, 0)

/-- An alternation of HIRs. When every branch is a literal, they go into a `LiteralTrie`,
which compiles to far fewer epsilon transitions. -/
def cAltSlice (self : Compiler) (exprs : Array Hir) : BuilderM ThompsonRef := do
  let literals := exprs.filterMap fun e => match e.kind with
    | .literal lit => some lit.bytes
    | _ => none
  if literals.size ≤ 1 || literals.size < exprs.size then
    return ← cAltIter (exprs.map self.c)
  let mut trie := if self.config.getReverse then LiteralTrie.reverse else LiteralTrie.forward
  for lit in literals do
    trie ← trie.add lit
  trie.compile
termination_by (sizeOf exprs, 1)

/-- Group `index` around `expr`, with capture states if the configuration wants them. -/
def cCap (self : Compiler) (index : UInt32) (name : Option String) (expr : Hir) :
    BuilderM ThompsonRef := do
  match self.config.getWhichCaptures with
  | .none => return ← self.c expr
  | .implicit => if index > 0 then return ← self.c expr
  | .all => pure ()
  let start ← Builder.addCaptureStart .ZERO index name
  let inner ← self.c expr
  let endId ← Builder.addCaptureEnd .ZERO index
  Builder.patch start inner.start
  Builder.patch inner.end endId
  return { start, «end» := endId }
termination_by (sizeOf expr, 1)

/-- Any repetition, greedy or lazy. -/
def cRepetition (self : Compiler) (rep : Hir.Repetition) : BuilderM ThompsonRef :=
  match rep.max with
  | some max =>
    if rep.min == 0 && max == 1 then self.cZeroOrOne rep.sub rep.greedy
    else if rep.min == max then self.cExactly rep.sub rep.min
    else self.cBounded rep.sub rep.greedy rep.min max
  | none => self.cAtLeast rep.sub rep.greedy rep.min
termination_by (sizeOf rep, 3)
decreasing_by all_goals (cases rep; simp_wf; apply Prod.Lex.left; omega)

/-- `expr{min,max}`: `min` copies, then `max - min` optional ones, each of which can skip to
the end directly (so an epsilon closure stays small). -/
def cBounded (self : Compiler) (expr : Hir) (greedy : Bool) (min max : UInt32) :
    BuilderM ThompsonRef := do
  let pre ← self.cExactly expr min
  if min == max then return pre
  let empty ← Builder.addEmpty
  let mut prevEnd := pre.end
  for _ in [min.toNat:max.toNat] do
    let union ← if greedy then Builder.addUnion #[] else Builder.addUnionReverse #[]
    let compiled ← self.c expr
    Builder.patch prevEnd union
    Builder.patch union compiled.start
    Builder.patch union empty
    prevEnd := compiled.end
  Builder.patch prevEnd empty
  return { start := pre.start, «end» := empty }
termination_by (sizeOf expr, 2)

/-- `expr{n,}`. With `n = 0` and an `expr` that can match the empty string, this is
`(expr+)?`, which keeps leftmost-first priorities right (rust-lang/regex#779). -/
def cAtLeast (self : Compiler) (expr : Hir) (greedy : Bool) (n : UInt32) :
    BuilderM ThompsonRef := do
  let addUnion := if greedy then Builder.addUnion #[] else Builder.addUnionReverse #[]
  if n == 0 then
    if expr.properties.minimumLen.any (· > 0) then
      let union ← addUnion
      let compiled ← self.c expr
      Builder.patch union compiled.start
      Builder.patch compiled.end union
      return { start := union, «end» := union }
    let compiled ← self.c expr
    let plus ← addUnion
    Builder.patch compiled.end plus
    Builder.patch plus compiled.start
    let question ← addUnion
    let empty ← Builder.addEmpty
    Builder.patch question compiled.start
    Builder.patch question empty
    Builder.patch plus empty
    return { start := question, «end» := empty }
  else if n == 1 then
    let compiled ← self.c expr
    let union ← addUnion
    Builder.patch compiled.end union
    Builder.patch union compiled.start
    return { start := compiled.start, «end» := union }
  else
    let pre ← self.cExactly expr (n - 1)
    let last ← self.c expr
    let union ← addUnion
    Builder.patch pre.end last.start
    Builder.patch last.end union
    Builder.patch union last.start
    return { start := pre.start, «end» := union }
termination_by (sizeOf expr, 2)

/-- `expr?` or `expr??`. -/
def cZeroOrOne (self : Compiler) (expr : Hir) (greedy : Bool) : BuilderM ThompsonRef := do
  let union ← if greedy then Builder.addUnion #[] else Builder.addUnionReverse #[]
  let compiled ← self.c expr
  let empty ← Builder.addEmpty
  Builder.patch union compiled.start
  Builder.patch union empty
  Builder.patch compiled.end empty
  return { start := union, «end» := empty }
termination_by (sizeOf expr, 1)

/-- `expr{n}`. -/
def cExactly (self : Compiler) (expr : Hir) (n : UInt32) : BuilderM ThompsonRef :=
  cConcat n.toNat fun _ => self.c expr
termination_by (sizeOf expr, 1)

end

/-! ### Compiling patterns -/

/-- Compile the HIRs, pattern `i` being `exprs[i]`, into one NFA. No HIRs give an NFA that
never matches. -/
def compile (self : Compiler) (exprs : Array Hir) : Except BuildError NFA := do
  if exprs.size > PatternID.LIMIT then throw (BuildError.tooManyPatterns exprs.size)
  let reverse := self.config.getReverse
  if reverse && self.config.getWhichCaptures.isAny then throw BuildError.unsupportedCaptures
  let m : BuilderM NFA := do
    modify fun b => b.clear.setUtf8 self.config.getUtf8 |>.setReverse reverse
      |>.setLookMatcher self.config.getLookMatcher
    Builder.setSizeLimit self.config.getNfaSizeLimit
    -- An unanchored prefix is added unless every pattern is anchored at the start (at the
    -- end, in reverse); without it, the anchored and unanchored start states are the same.
    let allAnchored := exprs.all fun e =>
      if reverse then e.properties.lookSetSuffix.contains .end
      else e.properties.lookSetPrefix.contains .start
    let anchored := !self.config.getUnanchoredPrefix || allAnchored
    let unanchoredPrefix ← if anchored then cEmpty
      else self.cAtLeast (Hir.dot .anyByte) false 0
    let compiled ← cAltIter <| exprs.map fun e => do
      let _ ← Builder.startPattern
      let one ← self.cCap 0 none e
      let matchStateId ← Builder.addMatch
      Builder.patch one.end matchStateId
      let _ ← Builder.finishPattern one.start
      return { start := one.start, «end» := matchStateId }
    Builder.patch unanchoredPrefix.end compiled.start
    Builder.buildM compiled.start unanchoredPrefix.start
  m.run' Builder.new

def buildManyFromHir (self : Compiler) (exprs : Array Hir) : Except BuildError NFA :=
  self.compile exprs

def buildFromHir (self : Compiler) (expr : Hir) : Except BuildError NFA :=
  self.buildManyFromHir #[expr]

/-- Parse each pattern, then compile them into one NFA. -/
def buildMany (self : Compiler) (patterns : Array String) : Except BuildError NFA := do
  let mut hirs := #[]
  for p in patterns do
    hirs := hirs.push (← (self.parser.parse p).mapError BuildError.syntax)
  self.buildManyFromHir hirs

def build (self : Compiler) (pattern : String) : Except BuildError NFA :=
  self.buildMany #[pattern]

end Compiler

namespace NFA

/-- `NFA::new`: compile one pattern with the default configuration. -/
def new (pattern : String) : Except BuildError NFA := Compiler.new.build pattern

/-- `NFA::new_many`: compile several patterns into one NFA. -/
def newMany (patterns : Array String) : Except BuildError NFA := Compiler.new.buildMany patterns

def config : Config := {}
def compiler : Compiler := {}

end NFA

end Leangrep.RegexAutomata.Nfa.Thompson

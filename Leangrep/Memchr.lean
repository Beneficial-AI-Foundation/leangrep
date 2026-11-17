/-!
Port of `memchr-2.8.3`: `src/memchr.rs` (the six `memchr`-family functions), with the
algorithm of the portable fallback `src/arch/all/memchr.rs` reduced to a plain byte loop, and
`src/memmem/mod.rs` (`find`, `rfind`) as a naive substring search.

This is the one module for hot primitives (DECISIONS.md, FFI policy): it is the only place
that may later get `@[extern]` implementations, each keeping the definition here as its body.

Deliberate differences from Rust:
- Rust takes a slice `&haystack[start..stop]` and returns offsets relative to it. Here every
  function takes the whole `ByteArray` plus `start` and `stop` (defaulting to the whole array)
  and returns an absolute offset. Out-of-range bounds are clamped (`stop` to the size, `start`
  to `stop`), where Rust slicing would panic.
- No SIMD, no Two-Way or Rabin-Karp, no searcher selection, no iterators (PLAN.md Phase 12).
-/
namespace Leangrep.Memchr

/-- Clamp `[start, stop)` to the haystack. -/
@[inline] private def clamp (hay : ByteArray) (start stop : Nat) : Nat × Nat :=
  let stop := min stop hay.size
  (min start stop, stop)

/-- The first `i` in `[start, stop)` with `p hay[i]`. -/
@[inline] private def findByte (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) :
    Option Nat :=
  let (start, stop) := clamp hay start stop
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := stop - (k + 1); if p hay[i]! then some i else go k
  go (stop - start)

/-- The last `i` in `[start, stop)` with `p hay[i]`. -/
@[inline] private def rfindByte (p : UInt8 → Bool) (hay : ByteArray) (start stop : Nat) :
    Option Nat :=
  let (start, stop) := clamp hay start stop
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := start + k; if p hay[i]! then some i else go k
  go (stop - start)

-- ponytail: byte-at-a-time loops, SIMD-free; an `@[extern]` memchr if Phase 12 profiling asks.

/-- The first occurrence of `n1` in `hay[start:stop]`. -/
def memchr (n1 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  findByte (· == n1) hay start stop

/-- The last occurrence of `n1` in `hay[start:stop]`. -/
def memrchr (n1 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  rfindByte (· == n1) hay start stop

/-- The first occurrence of `n1` or `n2` in `hay[start:stop]`. -/
def memchr2 (n1 n2 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  findByte (fun b => b == n1 || b == n2) hay start stop

/-- The last occurrence of `n1` or `n2` in `hay[start:stop]`. -/
def memrchr2 (n1 n2 : UInt8) (hay : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  rfindByte (fun b => b == n1 || b == n2) hay start stop

/-- The first occurrence of `n1`, `n2` or `n3` in `hay[start:stop]`. -/
def memchr3 (n1 n2 n3 : UInt8) (hay : ByteArray) (start : Nat := 0)
    (stop : Nat := hay.size) : Option Nat :=
  findByte (fun b => b == n1 || b == n2 || b == n3) hay start stop

/-- The last occurrence of `n1`, `n2` or `n3` in `hay[start:stop]`. -/
def memrchr3 (n1 n2 n3 : UInt8) (hay : ByteArray) (start : Nat := 0)
    (stop : Nat := hay.size) : Option Nat :=
  rfindByte (fun b => b == n1 || b == n2 || b == n3) hay start stop

/-- Does `needle` occur in `hay` at offset `i`? The caller ensures `i + needle.size` is in
bounds. -/
@[inline] private def matchesAt (hay needle : ByteArray) (i : Nat) : Bool :=
  needle.size.all fun j _ => hay[i + j]! == needle[j]!

-- ponytail: naive O(n·m) substring search; Two-Way (`arch/all/twoway.rs`) in Phase 12.

/-- The first occurrence of `needle` in `hay[start:stop]`. An empty needle matches at `start`,
as in Rust (`memmem::find` reports empty matches at every position). -/
def memmem.find (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  let (start, stop) := clamp hay start stop
  if stop - start < needle.size then none else
  -- Candidates are `start ..= stop - needle.size`.
  let last := stop - needle.size
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := last + 1 - (k + 1); if matchesAt hay needle i then some i else go k
  go (last + 1 - start)

/-- The last occurrence of `needle` in `hay[start:stop]`. An empty needle matches at `stop`,
as in Rust. -/
def memmem.rfind (hay needle : ByteArray) (start : Nat := 0) (stop : Nat := hay.size) :
    Option Nat :=
  let (start, stop) := clamp hay start stop
  if stop - start < needle.size then none else
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let i := start + k; if matchesAt hay needle i then some i else go k
  go (stop - needle.size + 1 - start)

end Leangrep.Memchr

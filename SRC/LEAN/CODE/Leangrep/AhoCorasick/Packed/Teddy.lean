import CODE.Leangrep.AhoCorasick.Packed.RabinKarp

/-!
Port of the searching half of `aho-corasick-1.1.4/src/packed/teddy/` (`generic.rs`: `Slim<V, BYTES>`,
`Fat<V, BYTES>`, `Teddy::verify64`, `verify_bucket`; `builder.rs`: the choice of searcher), as C behind
`@[extern]` (`c/leangrep_teddy.c`). PLAN.md P21.16, DECISIONS.md A-77 and A-78. The blob the C reads is
built in Lean (`Teddy/Builder.lean`).

`Teddy.find` is the searcher; `Teddy.findWith` forces one of the four, for suite `teddy`. As for
`Memchr.memchr` (P13.12, A-26), the Lean body of each is the definition, the one the kernel and every
proof see; compiled callers run the C, and suite `teddy` compares the two. The body is `findAtSkip`, so `Choice.find` is, by definition, what it was before
P21.16, and no proof of `LeangrepProofs` changes. The C answers `findAt` (the leftmost-first needle):
the two are equal for every table `Skip.new` builds (`findAtSkip_eq`, P13.7), and the prefilter holds
no other (`Choice.new_eq_rabinKarp`).

Deliberate differences from Rust:
- The C answers `findAt`'s question for any range, where Rust's Teddy needs a span of at least its
  minimum length (`16 + maskLen - 1` bytes, 32 for slim 256-bit) and falls back to Rabin-Karp
  (`api.rs`): below the minimum, and where Teddy is not used (no SSSE3, not x86-64, or `maskLen` 1
  with more than 16 needles, as `builder.rs` decides), the C runs a scalar scan with the slim masks.
- The C reads the needles from `t.patterns` and the masks and buckets from `t.blob`; the other two
  arguments only give the body.
-/
namespace Leangrep.AhoCorasick.Packed

/-- The leftmost-first needle of `hay[pos : stop]` (`stop` clamped to the haystack): `rk.findAtSkip s`,
run as C over `t`, the Teddy searcher of `s` (`s.teddy`). -/
@[extern "leangrep_teddy_find"]
def Teddy.find (_t : @& Teddy) (rk : @& RabinKarp) (s : @& RabinKarp.Skip) (hay : @& ByteArray)
    (pos stop : @& Nat) : Option Match :=
  rk.findAtSkip s hay pos stop

/-- `find` with the searcher forced (`w`: 0 the scalar scan, 1 slim 128-bit, 2 slim 256-bit, 3 fat; any
other `w` the choice of `find`), for suite `teddy`. A searcher the CPU lacks runs the best it has. -/
@[extern "leangrep_teddy_find_with"]
def Teddy.findWith (_w : UInt8) (_t : @& Teddy) (rk : @& RabinKarp) (s : @& RabinKarp.Skip)
    (hay : @& ByteArray) (pos stop : @& Nat) : Option Match :=
  rk.findAtSkip s hay pos stop

end Leangrep.AhoCorasick.Packed

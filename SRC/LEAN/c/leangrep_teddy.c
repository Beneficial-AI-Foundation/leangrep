/*
 * c/leangrep_teddy.c: the C side of `Teddy.find` (Leangrep/AhoCorasick/Packed/Teddy.lean, PLAN.md P21.16,
 * DECISIONS.md A-77 and A-78): aho-corasick-1.1.4's Teddy (`packed/teddy/generic.rs`: `Slim<V, BYTES>`,
 * `Fat<V, BYTES>`, `Teddy<N>::verify64`, `verify_bucket`; `builder.rs`: the choice of searcher).
 *
 * The answer is `RabinKarp.findAt`'s: the least position `p` in `[pos, stop)` at which some needle is a
 * prefix of `hay[p:stop]`, and there the least such ID. Teddy's masks find candidate positions, in order;
 * a candidate's bucket is verified needle by needle in ID order. Needles whose first `mask_len` bytes have
 * the same low nybbles share a bucket (`Teddy::new`, in `Teddy/Builder.lean`), so every needle that matches
 * at one position is in one bucket, and the first verified is the least ID.
 *
 * The masks and buckets are the blob that `Teddy.build` (Lean) made from the needles: its layout is the
 * table in `Teddy/Builder.lean`, read here by offset (no struct). The needles are read from the Lean array.
 * The Lean body of `Teddy.find` stays the definition (the kernel and every proof see only it); only
 * compiled callers reach this file, and suite `teddy` compares the two.
 *
 * The searcher, chosen as `builder.rs` chooses on x86-64, once (the CPU is asked on the first call):
 * fat Teddy (AVX2, 16 buckets) above 32 needles; else slim 256-bit with AVX2 (slim 128-bit below its
 * minimum span); else slim 128-bit with SSSE3. No Teddy (the scalar scan below, over the slim masks) for
 * `mask_len` 1 with more than 16 needles, without SSSE3, below Teddy's minimum span (Rust falls back to
 * Rabin-Karp there, `api.rs`), and on every other architecture (the vector code is under `__x86_64__`).
 *
 * Conventions, as in c/leangrep_memchr.c: every argument is borrowed (`@&`), nothing is freed here. A `Nat`
 * that is not a scalar is at least 2^63: as `stop` it clamps to the haystack's size, as `pos` it is past
 * `stop` (no match). `Option Match` is `lean_box(0)` for `none`, a constructor of tag 1 with one field for
 * `some`; `Match` is a constructor of tag 0 with three `Nat` fields (`id`, `start`, `stop`), each below 2^63.
 */
#include <lean/lean.h>

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__x86_64__)
#include <immintrin.h>
#endif

/* The blob (Teddy/Builder.lean). */
#define BLOB_SIZE 704
#define OFF_MASK_LEN 0
#define OFF_NPAT 1
#define OFF_MIN_LEN 8
#define OFF_BSTART 16
#define OFF_FBSTART 32
#define OFF_IDS 64
#define OFF_FIDS 128
#define OFF_LO 192
#define OFF_HI 320
#define OFF_FLO 448
#define OFF_FHI 576

/* A searcher, on the stack: the blob and the needles. */
struct teddy {
    const uint8_t *blob;
    b_lean_obj_arg pats;
    size_t npat, mask_len, min_len;
};

/* Is needle `id` a prefix of [p, end)? An inline compare: libc's memcmp through the PLT cost a third of a
 * dense case (session 477). */
__attribute__((always_inline)) static inline int is_prefix(const struct teddy *t, size_t id, const uint8_t *p, const uint8_t *end) {
    b_lean_obj_arg pat = lean_array_get_core(t->pats, id);
    size_t len = lean_sarray_size(pat);
    if ((size_t)(end - p) < len) return 0;
    const uint8_t *q = lean_sarray_cptr(pat);
    size_t i = 0;
    for (; i + 8 <= len; i += 8) {
        uint64_t a, b;
        memcpy(&a, p + i, 8);
        memcpy(&b, q + i, 8);
        if (a != b) return 0;
    }
    for (; i < len; i++)
        if (p[i] != q[i]) return 0;
    return 1;
}

/* `verify_bucket`: the first needle of slim bucket `b` (fat if `fat`) that is a prefix of [p, end). */
__attribute__((always_inline)) static inline int verify_bucket(const struct teddy *t, int fat, unsigned b, const uint8_t *p, const uint8_t *end,
                                size_t *id_out) {
    const uint8_t *starts = t->blob + (fat ? OFF_FBSTART : OFF_BSTART);
    const uint8_t *ids = t->blob + (fat ? OFF_FIDS : OFF_IDS);
    for (unsigned i = starts[b]; i < starts[b + 1]; i++)
        if (is_prefix(t, ids[i], p, end)) {
            *id_out = ids[i];
            return 1;
        }
    return 0;
}

/* The scalar scan: each position's first `mask_len` bytes through the slim masks, then the buckets that
 * pass. Below Teddy's minimum span, and wherever Teddy is not used. */
static int scalar_find(const struct teddy *t, const uint8_t *start, const uint8_t *end, size_t *id_out,
                       const uint8_t **at) {
    const uint8_t *lo = t->blob + OFF_LO, *hi = t->blob + OFF_HI;
    for (const uint8_t *p = start; (size_t)(end - p) >= t->min_len; p++) {
        unsigned m = 0xFF;
        for (size_t i = 0; i < t->mask_len && m; i++) m &= lo[32 * i + (p[i] & 0xF)] & hi[32 * i + (p[i] >> 4)];
        while (m) {
            unsigned b = (unsigned)__builtin_ctz(m);
            m &= m - 1;
            if (verify_bucket(t, 0, b, p, end, id_out)) {
                *at = p;
                return 1;
            }
        }
    }
    return 0;
}

/* No blob (no needle, an empty one, or more than 64: `Teddy.build` is empty; no searcher of the port
 * reaches this): every position, every needle in ID order. */
static int brute_find(b_lean_obj_arg pats, const uint8_t *start, const uint8_t *end, size_t *id_out,
                      const uint8_t **at) {
    struct teddy t = {NULL, pats, lean_array_size(pats), 0, 0};
    for (const uint8_t *p = start;; p++) {
        for (size_t id = 0; id < t.npat; id++)
            if (is_prefix(&t, id, p, end)) {
                *id_out = id;
                *at = p;
                return 1;
            }
        if (p == end) return 0;
    }
}

#if defined(__x86_64__)

/* `Teddy<8>::verify64` (`bits` 8, slim) or `Teddy<16>::verify64` (16, fat) on the positions from `cur`. Always
 * inlined, so that `bits` is a constant (a shift, not a division). */
__attribute__((always_inline)) static inline int verify64(const struct teddy *t, unsigned bits, const uint8_t *cur, const uint8_t *end,
                           uint64_t c, size_t *id_out, const uint8_t **at) {
    while (c) {
        unsigned bit = (unsigned)__builtin_ctzll(c);
        c &= c - 1;
        const uint8_t *p = cur + bit / bits;
        if (verify_bucket(t, bits == 16, bit % bits, p, end, id_out)) {
            *at = p;
            return 1;
        }
    }
    return 0;
}

/* ---- slim, 128-bit (SSSE3) ---- */

#define T128 __attribute__((target("ssse3"), always_inline)) static inline

T128 __m128i members128(__m128i chunk, __m128i lo, __m128i hi) {
    __m128i m = _mm_set1_epi8(0xF);
    __m128i hlo = _mm_and_si128(chunk, m);
    __m128i hhi = _mm_and_si128(_mm_srli_epi16(chunk, 4), m);
    return _mm_and_si128(_mm_shuffle_epi8(lo, hlo), _mm_shuffle_epi8(hi, hhi));
}

/* `Slim<__m128i, BYTES>::find`; BYTES is a constant after inlining. (SSSE3 has no `_mm_extract_epi64` or
 * `_mm_testz_si128`: SSE4.1.) */
T128 int find128(const struct teddy *t, const uint8_t *start, const uint8_t *end, const int BYTES, size_t *id_out,
                 const uint8_t **at) {
    const uint8_t *lo = t->blob + OFF_LO, *hi = t->blob + OFF_HI;
    __m128i lo0 = _mm_loadu_si128((const __m128i *)lo), hi0 = _mm_loadu_si128((const __m128i *)hi);
    __m128i lo1 = _mm_loadu_si128((const __m128i *)(lo + 32)), hi1 = _mm_loadu_si128((const __m128i *)(hi + 32));
    __m128i lo2 = _mm_loadu_si128((const __m128i *)(lo + 64)), hi2 = _mm_loadu_si128((const __m128i *)(hi + 64));
    __m128i lo3 = _mm_loadu_si128((const __m128i *)(lo + 96)), hi3 = _mm_loadu_si128((const __m128i *)(hi + 96));
    const __m128i ones = _mm_set1_epi8((char)0xFF);
    __m128i p0 = ones, p1 = ones, p2 = ones;
    const uint8_t *cur = start + (BYTES - 1);
    for (int last = 0;; last = 1) {
        while (cur <= end - 16 || last) {
            __m128i chunk = _mm_loadu_si128((const __m128i *)cur), res;
            __m128i r0 = members128(chunk, lo0, hi0);
            if (BYTES == 1) {
                res = r0;
            } else {
                __m128i r1 = members128(chunk, lo1, hi1);
                if (BYTES == 2) {
                    res = _mm_and_si128(_mm_alignr_epi8(r0, p0, 15), r1);
                    p0 = r0;
                } else {
                    __m128i r2 = members128(chunk, lo2, hi2);
                    if (BYTES == 3) {
                        res = _mm_and_si128(_mm_and_si128(_mm_alignr_epi8(r0, p0, 14), _mm_alignr_epi8(r1, p1, 15)),
                                            r2);
                        p0 = r0;
                        p1 = r1;
                    } else {
                        __m128i r3 = members128(chunk, lo3, hi3);
                        res = _mm_and_si128(_mm_and_si128(_mm_alignr_epi8(r0, p0, 13), _mm_alignr_epi8(r1, p1, 14)),
                                            _mm_and_si128(_mm_alignr_epi8(r2, p2, 15), r3));
                        p0 = r0;
                        p1 = r1;
                        p2 = r2;
                    }
                }
            }
            if (_mm_movemask_epi8(_mm_cmpeq_epi8(res, _mm_setzero_si128())) != 0xFFFF) {
                const uint8_t *c = cur - (BYTES - 1);
                uint64_t c0 = (uint64_t)_mm_cvtsi128_si64(res);
                uint64_t c1 = (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(res, res));
                if (c0 && verify64(t, 8, c, end, c0, id_out, at)) return 1;
                if (c1 && verify64(t, 8, c + 8, end, c1, id_out, at)) return 1;
            }
            if (last) return 0;
            cur += 16;
        }
        if (cur >= end) return 0;
        /* the last chunk ends at `end`; it overlaps the previous one, whose candidates failed */
        cur = end - 16;
        p0 = p1 = p2 = ones;
    }
}

__attribute__((target("ssse3"))) static int find128_any(const struct teddy *t, const uint8_t *s, const uint8_t *e,
                                                        size_t *id, const uint8_t **at) {
    switch (t->mask_len) {
    case 1: return find128(t, s, e, 1, id, at);
    case 2: return find128(t, s, e, 2, id, at);
    case 3: return find128(t, s, e, 3, id, at);
    default: return find128(t, s, e, 4, id, at);
    }
}

/* ---- slim, 256-bit (AVX2): the 16-byte masks in both halves ---- */

#define T256 __attribute__((target("avx2"), always_inline)) static inline

T256 __m256i members256(__m256i chunk, __m256i lo, __m256i hi) {
    __m256i m = _mm256_set1_epi8(0xF);
    __m256i hlo = _mm256_and_si256(chunk, m);
    __m256i hhi = _mm256_and_si256(_mm256_srli_epi16(chunk, 4), m);
    return _mm256_and_si256(_mm256_shuffle_epi8(lo, hlo), _mm256_shuffle_epi8(hi, hhi));
}

/* vector.rs `shift_in_{one,two,three}_bytes` for `__m256i`: [prev[32-N..32], self[0..32-N]]. */
#define SHIFT256(self, prev, N) _mm256_alignr_epi8((self), _mm256_permute2x128_si256((prev), (self), 0x21), 16 - (N))

T256 int find256(const struct teddy *t, const uint8_t *start, const uint8_t *end, const int BYTES, size_t *id_out,
                 const uint8_t **at) {
    const uint8_t *lo = t->blob + OFF_LO, *hi = t->blob + OFF_HI;
    __m256i lo0 = _mm256_loadu_si256((const __m256i *)lo), hi0 = _mm256_loadu_si256((const __m256i *)hi);
    __m256i lo1 = _mm256_loadu_si256((const __m256i *)(lo + 32)), hi1 = _mm256_loadu_si256((const __m256i *)(hi + 32));
    __m256i lo2 = _mm256_loadu_si256((const __m256i *)(lo + 64)), hi2 = _mm256_loadu_si256((const __m256i *)(hi + 64));
    __m256i lo3 = _mm256_loadu_si256((const __m256i *)(lo + 96)), hi3 = _mm256_loadu_si256((const __m256i *)(hi + 96));
    const __m256i ones = _mm256_set1_epi8((char)0xFF);
    __m256i p0 = ones, p1 = ones, p2 = ones;
    const uint8_t *cur = start + (BYTES - 1);
    for (int last = 0;; last = 1) {
        while (cur <= end - 32 || last) {
            __m256i chunk = _mm256_loadu_si256((const __m256i *)cur), res;
            __m256i r0 = members256(chunk, lo0, hi0);
            if (BYTES == 1) {
                res = r0;
            } else {
                __m256i r1 = members256(chunk, lo1, hi1);
                if (BYTES == 2) {
                    res = _mm256_and_si256(SHIFT256(r0, p0, 1), r1);
                    p0 = r0;
                } else {
                    __m256i r2 = members256(chunk, lo2, hi2);
                    if (BYTES == 3) {
                        res = _mm256_and_si256(_mm256_and_si256(SHIFT256(r0, p0, 2), SHIFT256(r1, p1, 1)), r2);
                        p0 = r0;
                        p1 = r1;
                    } else {
                        __m256i r3 = members256(chunk, lo3, hi3);
                        res = _mm256_and_si256(_mm256_and_si256(SHIFT256(r0, p0, 3), SHIFT256(r1, p1, 2)),
                                               _mm256_and_si256(SHIFT256(r2, p2, 1), r3));
                        p0 = r0;
                        p1 = r1;
                        p2 = r2;
                    }
                }
            }
            if (!_mm256_testz_si256(res, res)) {
                const uint8_t *c = cur - (BYTES - 1);
                uint64_t l[4];
                _mm256_storeu_si256((__m256i *)l, res);
                for (int i = 0; i < 4; i++)
                    if (l[i] && verify64(t, 8, c + 8 * i, end, l[i], id_out, at)) return 1;
            }
            if (last) return 0;
            cur += 32;
        }
        if (cur >= end) return 0;
        cur = end - 32;
        p0 = p1 = p2 = ones;
    }
}

__attribute__((target("avx2"))) static int find256_any(const struct teddy *t, const uint8_t *s, const uint8_t *e,
                                                       size_t *id, const uint8_t **at) {
    switch (t->mask_len) {
    case 1: return find256(t, s, e, 1, id, at);
    case 2: return find256(t, s, e, 2, id, at);
    case 3: return find256(t, s, e, 3, id, at);
    default: return find256(t, s, e, 4, id, at);
    }
}

/* ---- fat (AVX2): 16 bytes a step, broadcast to both halves; the low half buckets 0-7, the high 8-15 ---- */

T256 int findfat(const struct teddy *t, const uint8_t *start, const uint8_t *end, const int BYTES, size_t *id_out,
                 const uint8_t **at) {
    const uint8_t *lo = t->blob + OFF_FLO, *hi = t->blob + OFF_FHI;
    __m256i lo0 = _mm256_loadu_si256((const __m256i *)lo), hi0 = _mm256_loadu_si256((const __m256i *)hi);
    __m256i lo1 = _mm256_loadu_si256((const __m256i *)(lo + 32)), hi1 = _mm256_loadu_si256((const __m256i *)(hi + 32));
    __m256i lo2 = _mm256_loadu_si256((const __m256i *)(lo + 64)), hi2 = _mm256_loadu_si256((const __m256i *)(hi + 64));
    __m256i lo3 = _mm256_loadu_si256((const __m256i *)(lo + 96)), hi3 = _mm256_loadu_si256((const __m256i *)(hi + 96));
    const __m256i ones = _mm256_set1_epi8((char)0xFF);
    __m256i p0 = ones, p1 = ones, p2 = ones;
    const uint8_t *cur = start + (BYTES - 1);
    for (int last = 0;; last = 1) {
        while (cur <= end - 16 || last) {
            __m256i chunk = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)cur)), res;
            __m256i r0 = members256(chunk, lo0, hi0);
            if (BYTES == 1) {
                res = r0;
            } else {
                __m256i r1 = members256(chunk, lo1, hi1);
                if (BYTES == 2) {
                    res = _mm256_and_si256(_mm256_alignr_epi8(r0, p0, 15), r1);
                    p0 = r0;
                } else {
                    __m256i r2 = members256(chunk, lo2, hi2);
                    if (BYTES == 3) {
                        res = _mm256_and_si256(
                            _mm256_and_si256(_mm256_alignr_epi8(r0, p0, 14), _mm256_alignr_epi8(r1, p1, 15)), r2);
                        p0 = r0;
                        p1 = r1;
                    } else {
                        __m256i r3 = members256(chunk, lo3, hi3);
                        res = _mm256_and_si256(
                            _mm256_and_si256(_mm256_alignr_epi8(r0, p0, 13), _mm256_alignr_epi8(r1, p1, 14)),
                            _mm256_and_si256(_mm256_alignr_epi8(r2, p2, 15), r3));
                        p0 = r0;
                        p1 = r1;
                        p2 = r2;
                    }
                }
            }
            if (!_mm256_testz_si256(res, res)) {
                /* `Teddy<16>::verify`: interleave the halves, so that each position has 16 bits (buckets 0-15) */
                __m256i sw = _mm256_permute4x64_epi64(res, 0x4E);
                __m256i v1 = _mm256_unpacklo_epi8(res, sw), v2 = _mm256_unpackhi_epi8(res, sw);
                uint64_t l[4] = {(uint64_t)_mm256_extract_epi64(v1, 0), (uint64_t)_mm256_extract_epi64(v1, 1),
                                 (uint64_t)_mm256_extract_epi64(v2, 0), (uint64_t)_mm256_extract_epi64(v2, 1)};
                const uint8_t *c = cur - (BYTES - 1);
                for (int i = 0; i < 4; i++)
                    if (l[i] && verify64(t, 16, c + 4 * i, end, l[i], id_out, at)) return 1;
            }
            if (last) return 0;
            cur += 16;
        }
        if (cur >= end) return 0;
        cur = end - 16;
        p0 = p1 = p2 = ones;
    }
}

__attribute__((target("avx2"))) static int findfat_any(const struct teddy *t, const uint8_t *s, const uint8_t *e,
                                                       size_t *id, const uint8_t **at) {
    switch (t->mask_len) {
    case 1: return findfat(t, s, e, 1, id, at);
    case 2: return findfat(t, s, e, 2, id, at);
    case 3: return findfat(t, s, e, 3, id, at);
    default: return findfat(t, s, e, 4, id, at);
    }
}

/* 2: AVX2, 1: SSSE3 only, 0: neither. Asked once; a race between threads writes the same value. */
static int cpu_level(void) {
    static int level = -1;
    if (level < 0) {
        __builtin_cpu_init();
        level = __builtin_cpu_supports("avx2") ? 2 : __builtin_cpu_supports("ssse3") ? 1 : 0;
    }
    return level;
}

#endif /* __x86_64__ */

/* The search of [start, end) (`end - start >= t->min_len`) by searcher `w`: 0 the scalar scan, 1 slim
 * 128-bit, 2 slim 256-bit (slim 128-bit below its minimum span), 3 fat; -1 `builder.rs`'s choice. A searcher
 * the CPU lacks, and a span below the searcher's minimum, run the scalar scan. */
static int teddy_find(const struct teddy *t, int w, const uint8_t *start, const uint8_t *end, size_t *id,
                      const uint8_t **at) {
#if defined(__x86_64__)
    size_t len = (size_t)(end - start);
    int level = cpu_level();
    if (w < 0) w = (t->mask_len == 1 && t->npat > 16) ? 0 : level == 2 ? (t->npat > 32 ? 3 : 2) : level;
    if ((w >= 2 && level < 2) || (w == 1 && level < 1)) w = level;
    if (w == 3) {
        if (len >= 16 + t->mask_len - 1) return findfat_any(t, start, end, id, at);
    } else if (w == 2 && len >= 32 + t->mask_len - 1) {
        return find256_any(t, start, end, id, at);
    } else if ((w == 1 || w == 2) && len >= 16 + t->mask_len - 1) {
        return find128_any(t, start, end, id, at);
    }
#else
    (void)w;
#endif
    return scalar_find(t, start, end, id, at);
}

/* Both entries. `t` is the structure `{patterns, blob}` (its proof field is erased): fields 0 and 1. */
static lean_obj_res find_entry(int w, b_lean_obj_arg t_o, b_lean_obj_arg hay, b_lean_obj_arg pos_o,
                               b_lean_obj_arg stop_o) {
    size_t size = lean_sarray_size(hay);
    size_t stop = lean_is_scalar(stop_o) ? lean_unbox(stop_o) : size;
    if (stop > size) stop = size;
    if (!lean_is_scalar(pos_o)) return lean_box(0);
    size_t pos = lean_unbox(pos_o);
    if (pos > stop) return lean_box(0);
    b_lean_obj_arg pats = lean_ctor_get(t_o, 0);
    b_lean_obj_arg blob_o = lean_ctor_get(t_o, 1);
    const uint8_t *base = lean_sarray_cptr(hay);
    size_t id;
    const uint8_t *at;
    int found;
    if (lean_sarray_size(blob_o) != BLOB_SIZE) {
        found = brute_find(pats, base + pos, base + stop, &id, &at);
    } else {
        const uint8_t *blob = lean_sarray_cptr(blob_o);
        size_t min_len = 0;
        for (int i = 7; i >= 0; i--) min_len = (min_len << 8) | blob[OFF_MIN_LEN + i];
        struct teddy t = {blob, pats, blob[OFF_NPAT], blob[OFF_MASK_LEN], min_len};
        found = stop - pos >= min_len && teddy_find(&t, w, base + pos, base + stop, &id, &at);
    }
    if (!found) return lean_box(0);
    size_t start = (size_t)(at - base);
    lean_object *m = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(m, 0, lean_box(id));
    lean_ctor_set(m, 1, lean_box(start));
    lean_ctor_set(m, 2, lean_box(start + lean_sarray_size(lean_array_get_core(pats, id))));
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, m);
    return r;
}

/* `Teddy.find (t : @& Teddy) (rk : @& RabinKarp) (s : @& Skip) (hay : @& ByteArray) (pos stop : @& Nat) :
 * Option Match`: `builder.rs`'s choice. `rk` and `s` give the Lean body only. */
lean_obj_res leangrep_teddy_find(b_lean_obj_arg t, b_lean_obj_arg rk, b_lean_obj_arg s, b_lean_obj_arg hay,
                                 b_lean_obj_arg pos, b_lean_obj_arg stop) {
    (void)rk;
    (void)s;
    return find_entry(-1, t, hay, pos, stop);
}

/* `Teddy.findWith (w : UInt8) ...`, for suite `teddy`: searcher `w` (0 to 3), any other `w` the choice. */
lean_obj_res leangrep_teddy_find_with(uint8_t w, b_lean_obj_arg t, b_lean_obj_arg rk, b_lean_obj_arg s,
                                      b_lean_obj_arg hay, b_lean_obj_arg pos, b_lean_obj_arg stop) {
    (void)rk;
    (void)s;
    return find_entry(w <= 3 ? (int)w : -1, t, hay, pos, stop);
}

/*
 * c/leangrep_memchr.c: the C side of `Memchr.memchr` and `Memchr.memrchr`
 * (Leangrep/Memchr.lean, PLAN.md P13.12, DECISIONS.md A-26).
 *
 * Each function is libc's `memchr` or `memrchr` behind the clamping of `Memchr.clamp`, and
 * returns what the Lean body returns: `stop` is clamped to the array's size, `start` to
 * `stop`, and the result is `some i` with `i` an absolute offset in `[start, stop)`, or
 * `none`. The Lean bodies stay the definitions (the kernel and every proof see only them);
 * only compiled callers reach this file, and suite `memchr` compares the two.
 *
 * Conventions, as in c/leangrep_os.c: the array and both `Nat`s are borrowed (`@&` on the
 * Lean side), so nothing is freed here. A `Nat` that is not a scalar is at least 2^63, larger
 * than any array: as `stop` it clamps to the size, as `start` it clamps to `stop` (a miss).
 * `Option Nat` is `lean_box(0)` for `none` and a constructor of tag 1 with one field for
 * `some`; an offset into an array is below 2^63, so it is always a scalar.
 */
#define _GNU_SOURCE
#include <lean/lean.h>

#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* macOS's libc has no `memrchr` (a GNU extension): a plain backwards scan with the same
 * contract, only so the port compiles there (it targets Linux, D-014). */
#ifdef __APPLE__
static void *memrchr(const void *s, int c, size_t n) {
    const unsigned char *p = (const unsigned char *)s + n;
    while (n--) {
        if (*--p == (unsigned char)c) return (void *)p;
    }
    return NULL;
}
#endif

/* `Memchr.clamp`: the range `[*start, *stop)` of an array of `size` bytes. */
static void clamp(size_t size, b_lean_obj_arg start_o, b_lean_obj_arg stop_o, size_t *start,
                  size_t *stop) {
    size_t stop_v = lean_is_scalar(stop_o) ? lean_unbox(stop_o) : size;
    if (stop_v > size) stop_v = size;
    size_t start_v = lean_is_scalar(start_o) ? lean_unbox(start_o) : stop_v;
    if (start_v > stop_v) start_v = stop_v;
    *start = start_v;
    *stop = stop_v;
}

/* `some i` (`i` below 2^63). */
static lean_obj_res mk_some(size_t i) {
    lean_object *r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, lean_box(i));
    return r;
}

lean_obj_res leangrep_memchr(uint8_t n1, b_lean_obj_arg hay, b_lean_obj_arg start_o,
                             b_lean_obj_arg stop_o) {
    size_t start, stop;
    clamp(lean_sarray_size(hay), start_o, stop_o, &start, &stop);
    if (start >= stop) return lean_box(0);
    const uint8_t *base = lean_sarray_cptr(hay);
    const uint8_t *p = memchr(base + start, n1, stop - start);
    return p == NULL ? lean_box(0) : mk_some((size_t)(p - base));
}

lean_obj_res leangrep_memrchr(uint8_t n1, b_lean_obj_arg hay, b_lean_obj_arg start_o,
                              b_lean_obj_arg stop_o) {
    size_t start, stop;
    clamp(lean_sarray_size(hay), start_o, stop_o, &start, &stop);
    if (start >= stop) return lean_box(0);
    const uint8_t *base = lean_sarray_cptr(hay);
    const uint8_t *p = memrchr(base + start, n1, stop - start);
    return p == NULL ? lean_box(0) : mk_some((size_t)(p - base));
}

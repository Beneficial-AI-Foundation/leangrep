#!/usr/bin/env python3
"""Corpus of the oracle's `stack` subcommand (PLAN.md P17.3b, TESTING.md section 3).

One line per sequence of operations on a `Vec<StateID>`, comma-separated: `p` (push), `e<n>`
(extend by n elements, as `epsilon_closure` extends with `alternates[1..].iter().rev()`), `x`
(pop). The oracle prints the capacity after each. By hand: the growth from empty by pushes, one
extend from empty, extends that fit and that do not, an extend of 0, pops that must not shrink,
an extend of more than twice the capacity; then 400 sequences from a fixed linear congruential
generator, up to 60 operations, with extends of 0 to 40.
"""

HAND = [
    "p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p,p",
    "e0", "e1", "e3", "e4", "e5", "e9", "e10", "e11", "e33",
    "e10,p", "e10,p,p,p,p,p,p,p,p,p,p,p",
    "p,e2", "p,e3", "p,e4", "p,e7", "p,p,p,p,e1", "p,p,p,p,e3", "p,p,p,p,e4",
    "p,p,p,p,e20", "p,p,p,p,p,p,p,p,e8", "p,p,p,p,p,p,p,p,e9", "p,p,p,p,p,p,p,p,e17",
    "p,p,p,p,p,x,x,x,x,x,p,p", "p,p,p,p,p,x,x,x,x,x,e20,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x",
    "e6,x,x,x,x,x,x,p,p,p,p,p,p,p,p,p,p",
    "p,e0,e0,p,e0",
    "e100", "p,e100", "e3,e3,e3,e3,e3,e3,e3,e3",
]


def lcg(seed):
    x = seed
    while True:
        x = (x * 1103515245 + 12345) & 0x7FFFFFFF
        yield x >> 8


def main():
    for h in HAND:
        print(h)
    g = lcg(2024)
    for _ in range(400):
        ops = []
        depth = 0
        for _ in range(1 + next(g) % 60):
            r = next(g) % 10
            if r < 4:
                ops.append("p")
                depth += 1
            elif r < 7:
                n = next(g) % 41
                ops.append(f"e{n}")
                depth += n
            elif depth > 0:
                ops.append("x")
                depth -= 1
            else:
                ops.append("p")
                depth += 1
        print(",".join(ops))


main()

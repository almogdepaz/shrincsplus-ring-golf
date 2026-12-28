#!/usr/bin/env python3
"""Exact port of the stop-mode marker coefficients ('dear') of the direct search.

Usage (from the repository root):  python3 -I -B scripts/three_stop_coefficients.py [--check]

Source, read only: pair_second_join.py `coefficients`, run in stop mode by
Uniform2754ChainRepairPhysicalCarrier.py (charge '0', so each shape count enters as n<<0),
with shapes/transitions/count from jointcover.py and marks from deep_shapes.py, all in the
private design tree. This port uses exact Fractions; --check repeats the original numpy
float arithmetic beside it and asserts the two agree exactly (every term is dyadic).

For a complete first cover of size m, `gen` lists the generation of each marker (first,
middle markers sorted, last). The coefficient poly[minimum][(i, j, l)] is the summed
marker-site factor over covers whose shallowest marker generation is >= minimum, with i, j, l
the numbers of markers placed in the three reuse pools (starts lag+4, lag+8, lag+12).
"""
import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache

H = 11
N = 1 << H


@cache
def marks():
    items = []
    for j in range(H):
        unit = N >> (j + 1)
        for x in range(2 ** j + 1):
            items.append((max(0, (2 * x - 1) * unit), min(N, (2 * x + 1) * unit), j, x))
    assert len({e[:2] for e in items}) == len(items)
    return sorted(items)


@cache
def transitions(l, r):
    return [(a, b, j, x) for a, b, j, x in marks() if l < a <= r and r < b]


@cache
def count(l, r, n):
    if r == N or n == 0:
        return int(r == N and n == 0)
    return sum(count(r, b, n - 1) for a, b, j, x in transitions(l, r))


def shapes(n, l=-1, r=0):
    if n == 0:
        if r == N:
            yield ()
        return
    for a, b, j, x in transitions(l, r):
        if count(r, b, n - 1):
            u = N >> (j + 1)
            for rest in shapes(n - 1, r, b):
                yield (((2 * x - 1) * u, (2 * x + 1) * u),) + rest


@cache
def generators(m):
    c = Counter()
    for z in shapes(m):
        js = [11 - ((b - a).bit_length() - 1) for a, b in z]
        c[(js[0], *sorted(js[1:-1]), js[-1])] += 1
    return c


def coefficients(m, lag):
    """{minimum: {(i,j,l): Fraction}} for minimum 0..5, exactly as the source prints."""
    @cache
    def first(gen):
        if not gen:
            return {(0, 0, 0): F(1)}
        i = len(gen) - 1
        j = gen[-1]
        latest = 9 + int(i > 0)
        u = j + int(i == m - 1)
        a = first(gen[:-1])
        b = dict(a)
        for pool, start in enumerate((lag + 4, lag + 8, lag + 12)):
            f = F(2) ** (-min(11, max(latest, start) - u))
            for key, v in a.items():
                k2 = list(key)
                k2[pool] += 1
                k2 = tuple(k2)
                b[k2] = b.get(k2, 0) + v * f
        return b
    z = {}
    for js, n in generators(m).items():
        lo = min(js)
        dst = z.setdefault(lo, {})
        for key, v in first(js).items():
            dst[key] = dst.get(key, 0) + v * n
    out = {}
    for minimum in range(6):
        acc = {}
        for lo, poly in z.items():
            if lo >= minimum:
                for key, v in poly.items():
                    acc[key] = acc.get(key, 0) + v
        out[minimum] = {k: v for k, v in acc.items() if v}
    return out


def float_source(m, lag):
    """The source's numpy arithmetic, kept literally, for --check."""
    import numpy as np
    z = np.zeros((9, m + 1, m + 1, m + 1))

    @cache
    def first(gen):
        if not gen:
            return np.ones((1, 1, 1))
        i = len(gen) - 1
        j = gen[-1]
        latest = 9 + int(i > 0)
        u = j + int(i == m - 1)
        a = first(gen[:-1])
        b = np.zeros((i + 2,) * 3)
        b[:-1, :-1, :-1] = a
        for start, dest in ((lag + 4, b[1:, :-1, :-1]), (lag + 8, b[:-1, 1:, :-1]), (lag + 12, b[:-1, :-1, 1:])):
            dest += a * 2. ** (-min(11, max(latest, start) - u))
        return b
    for js, n in generators(m).items():
        z[min(js)] += first(js) * (n << 0)
    out = {}
    for minimum in range(6):
        a = z[minimum:].sum(0)
        out[minimum] = {(int(i), int(j), int(l)): a[i, j, l] for i, j, l in zip(*np.nonzero(a))}
    return out


def main(argv):
    check = "--check" in argv
    for m in range(3, 11):
        g = generators(m)
        line = f"m={m}: {sum(g.values())} covers, {len(g)} generation lists"
        if m == 3:
            line += "; " + ", ".join(f"{js}x{n}" for js, n in sorted(g.items()))
        print(line)
        for lag in range(4):
            ex = coefficients(m, lag)
            if check:
                fl = float_source(m, lag)
                for mi in range(6):
                    assert set(ex[mi]) == set(fl[mi]), (m, lag, mi)
                    for k, v in ex[mi].items():
                        assert float(v) == fl[mi][k], (m, lag, mi, k, v, fl[mi][k])
            if m == 3:
                for mi in range(6):
                    if ex[mi]:
                        print(f"  lag {lag} min {mi}: " + ", ".join(f"{k}:{v}" for k, v in sorted(ex[mi].items())))
    if check:
        print("check: exact Fractions equal the source's float arithmetic at every coefficient")


if __name__ == "__main__":
    main(sys.argv[1:])

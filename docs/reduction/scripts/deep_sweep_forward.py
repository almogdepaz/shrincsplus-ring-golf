"""Positive forward contraction for Large.hs. See DeepSweep.md."""
from collections import Counter
from fractions import Fraction as F
from functools import cache, lru_cache
from math import ceil, comb, factorial, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early
import Uniform2754WorkerThreeEarlyWords as words

sw = early.sweep
BITS = 600
Z = 1 << BITS
B = 2048
S = 1 << 112


@cache
def laws(book, support):
    """Return the exact numerator for each actual unresolved mask."""
    n = words.BOOKS[book][1]
    before = (29, 15, 12, 12)[book]
    after = 15 if not book else 12
    order = 14 if support else 0
    D = 16*n
    assert n * D**before * (4*D)**order < Z
    # A survivor shifts by one base-Z digit. Discard degrees above the cap.
    keep = Z**(after+1) - 1
    sums = [[[0]*16 for _ in range(order+1)] for _ in range(before+1)]
    for mask, profiles in enumerate(words.profiles(book)):
        grouped = Counter()
        for factors, mult in profiles.items():
            packed = [x + y*Z for x, y in factors]
            arrivals = sum(packed[i+1] for i in range(4) if support & (1 << i))
            grouped[packed[0], arrivals] += mult
        for (old, new), mult in grouped.items():
            left = mult
            for row in sums:
                term = left
                for cell in row:
                    cell[mask] += term
                    term = term * new & keep
                left = left * old & keep

    # Invert the intersection counts before charging H. Check each digit
    # against its original mask total to rule out borrows between digits.
    out = []
    for c, row in enumerate(sums):
        by_h = [[] for _ in range(after+1)]
        for m, events in enumerate(row):
            bins = list(events)
            for bit in (1, 2, 4, 8):
                for i in range(16):
                    if not i & bit:
                        bins[i] -= bins[i | bit]
            for h in range(after+1):
                actual = tuple((v >> (h*BITS)) % Z for v in bins)
                assert sum(actual) == (events[0] >> (h*BITS)) % Z
                if any(actual):
                    assert h <= c+m
                    by_h[h].append((m, actual))
        out.append(by_h)
    den = n * D**before * (2*B*D)**order * factorial(order) * S**4
    return out, D, before, order, den


@lru_cache(maxsize=96)
def exits(book, support, price, lo, hi):
    rows, D, before, order, den = laws(book, support)
    factors = [price**m * (2*B*D)**(order-m) * (factorial(order)//factorial(m))
               for m in range(order+1)]
    cells = []
    for c, row in enumerate(rows):
        for h, series in enumerate(row):
            totals = [[0]*16, [0]*16]
            for m, masks in series:
                count = c+m-h
                if count > hi:
                    continue
                dest = totals[count > lo]
                for i, v in enumerate(masks):
                    dest[i] += factors[m]*v
            for crossed, block in enumerate(totals):
                if any(block):
                    cells.append((c, h, crossed, [v * D**(before-c) for v in block]))
    return den, cells


def forward(u, q, e, old):
    rates, _, guard, charges = sw.prices(u, q, e)
    assert S == sw.S and len(charges) == 44
    below = [comb(q, i) * (u-1)**(q-i) for i in range(30)]
    above = [0]*30
    if not old:
        above, below = below, above
    den = u**q
    for block in range(11):
        book = 0 if block == 0 else 1 if block == 1 else 2 if block < 8 else 3
        start = 4*block
        hits = rates[start:start+4]
        support = sum(1 << i for i, x in enumerate(hits) if x)
        width = 2 if not block and u == 16 else 0
        lo, hi = (old+width, e+width) if block < 9 else (29, 29)
        divisor, transition = exits(book, support, max(hits), lo, hi)
        den *= divisor
        cost = [prod(charges[start+i] if mask & (1 << i) else S for i in range(4))
                for mask in range(16)]
        a = [0]*(13 if block else 16)
        b = [0]*len(a)
        for c, h, cross, coeff in transition:
            v = sum(x*y for x, y in zip(cost, coeff, strict=True))
            b[h] += v*above[c]
            (b if cross else a)[h] += v*below[c]
        below, above = a, b
    terminal = words.guardend(guard)
    unit = lcm(*(v.denominator for v in terminal))
    result = sum(x * v.numerator * (unit//v.denominator)
                 for x, v in zip(above, terminal, strict=True))
    return F(result, den*unit)


def geometry():
    """Enumerate relative offsets from the two-step child and forward turns."""
    signed = lambda x: (x + 1024) % 2049 - 1024
    guard = {x for x in range(-1024, 1025) if abs(signed(4*x)) <= 3}
    assert guard == {0, -512, 512, -513, 513, -1024, 1024}
    for suffix in range(512):
        turn = suffix % 2
        occupied = {1024, 1025, 1023 if turn else 1026}
        for lag in range(2, 10):
            tail = suffix % (1 << lag)
            far = 1 - (tail >> (lag-1))
            length = 1 << (lag-2)
            start = 3*far*length - tail + 1024
            band = {signed(start+i) for i in range(length+1)}
            assert not band.intersection(map(signed, occupied))
            occupied.update(band)
            keep = band if lag < 9 else {signed(start+i) for i in range(1, length)}
            assert not keep.intersection(guard)
            end = band if lag > 2 else {signed(start+far)}
            for parent in guard | {-1023, 1023, -1, 1}:
                assert all(signed(2*parent+b-turn) not in end for b in (0,1))

    from Uniform2754WorkerThreeEarlyWave import coverage, known
    for q in range(46, 74):
        K = known(q)
        for t, target in enumerate(coverage(q)):
            r = min(3, 36-t)
            maximum = min(256, (K[t+10+r]+q*(2**r-1)) // 2**r)
            assert 0 < target == 256-maximum-2*(t == 35)


def main():
    geometry()
    weights = early.weights()
    totals = Counter()
    cases = same = 0
    minimum = F(1)
    maximum_error = F(0)
    for u, q in sorted(weights):
        if q < 46:
            continue
        exact = upper = sw.spill(u,q)
        previous = 0
        for e in (1, 2, 3, 5, 8, 13, 20, 29):
            positive = forward(u,q,e,previous)
            top = sw.valued(u,q,e,e,1)
            bottom = sw.valued(u,q,e,previous,-1) if previous else 0
            low = sw.valued(u,q,e,e,-1)
            high = sw.valued(u,q,e,previous,1) if previous else 0
            assert max(0, low-high) <= positive <= top-bottom
            cases += 1
            exact += positive
            upper += top-bottom
            previous = e
        assert 0 <= exact <= upper <= 1
        w = weights[u,q]
        t = ceil(w*upper)
        assert t-1 < w*upper <= t
        same += ceil(w*exact) == t
        minimum = min(minimum, t-w*upper, w*exact-(t-1))
        maximum_error = max(maximum_error, w*(upper-exact))
        totals[u] += t
        sw.layers.cache_clear()
        print(u, q, t, flush=True)
    print("Brackets", cases, "equal tick ceilings", same, "widths", totals)
    print("Minimum margin (millionths of a tick)", int(minimum * 10**6))
    print("Maximum rounding loss (ceiling in trillionths)", ceil(maximum_error * 10**12))
    assert cases == 624 and same == 78 and minimum > 0 and totals == {16:1199707, 32:4037459, 64:47150}
    assert sum(totals.values()) == 5284316


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()

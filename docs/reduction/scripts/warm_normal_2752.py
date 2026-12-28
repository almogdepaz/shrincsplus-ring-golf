"""Check upper rounding of packed single-slot rear menus at 2,752 bytes."""
import argparse
from functools import cache
from itertools import zip_longest
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_prune_counts_2752 import g, roots, shared, walk

UNIT, WIDTH, PREC = 80, 320, 68


def schedule(q, slot, degree, caps):
    levels = list(reversed(g.menu(slot, False, 2).items()))
    rows = [{} for _ in levels]

    @cache
    def children(i, r):
        if r <= 0 or i == len(levels):
            return []
        v = levels[i][0]
        act = g.code(q, slot, v, r)
        if act == 0:
            return []
        if act == 1:
            return [(i, r-u, 1) for u, _ in levels[i:]]
        assert act == 2
        return [(i+1, r-j*v, j) for j in range(1+min(degree, (r+v-1)//v))]

    @cache
    def minimum(i, r):
        if r <= 0:
            return 0
        if i == len(levels):
            return degree+1
        return min((j+minimum(k, u) for k, u, j in children(i, r)), default=0)

    def visit(i, r, d):
        if d < minimum(i, r) or not children(i, r) or d <= rows[i].get(r, -1):
            return
        rows[i][r] = d
        for k, u, j in children(i, r):
            visit(k, u, d-j)

    for r in caps:
        visit(0, r, degree)
    minimum.cache_clear()
    children.cache_clear()
    return levels, rows


def rounded_weight(j):
    a = factorial(j)
    w = ((1 << (32*j))+a-1)//a
    e = 32*j-(a.bit_length()-1)
    return ((w << PREC)+(1 << e)-1) >> e


def add_bounds(left, right, shift, weight):
    return [(x << shift)+y*weight for x, y in zip_longest(left, right, fillvalue=0)]


def calculate(q, slot, degree, caps, fresh, rounded, bounds_only=False):
    levels, rows = schedule(q, slot, degree, caps)
    bits = WIDTH if rounded else 53*degree+4
    line = bits*(degree+1)
    plane = line*(degree+1)
    one = 1 << UNIT if rounded else 1
    memo = {}
    peak = 0
    pad = max(104, 32+6*(q-1)) if degree > 12 else 104

    def read(i, r, d):
        if r <= 0 or (i < len(levels) and g.code(q, slot, levels[i][0], r) == 0):
            return (0 if bounds_only else one), [one]
        val, top = memo.get((i, r), (0, []))
        if val.bit_length() > (d+1)*plane:
            val &= (1 << ((d+1)*plane))-1
        return val, top[:d+1]

    def push(fee, x, t):
        a, b, c, d = fee
        u, v = max(a, pad*b), max(c, pad*d)
        m, n = (max(a, 12*b), max(c, 12*d)) if fresh else (u, v)
        if rounded:
            assert v%4 == n%4 == 0
            b, v, n, d = b << 8, v >> 2, n >> 2, d << 6
        z = x & ((1 << bits)-1)
        lo = x*u-z*(u-m)+((x*b) << bits)
        hi = x*v-z*(v-n)+((x*d) << bits)
        bounds = [0]+[e*(u+b+v+d) for e in t] if t else []
        return (lo+(hi << line)) << plane, bounds

    @cache
    def masks(d, shift):
        digit = b'\x01'+b'\x00'*(bits//8-1)
        rep = int.from_bytes(digit*((d+1)*(degree+1)**2), 'little')
        return rep*((1 << shift)-1), rep*((1 << (bits-shift))-1)

    def finish(x, t, d, shift):
        nonlocal peak
        if not rounded:
            shift = 0
        peak = max(peak, (max(t, default=0)+(1 << shift)-1).bit_length())
        assert peak <= bits, (q, slot, degree, peak)
        if x and shift:
            bias, keep = masks(d, shift)
            x = ((x+bias) >> shift) & keep
        return x, [(u+(1 << shift)-1) >> shift for u in t]

    for i in reversed(range(len(levels))):
        v, fee = levels[i]
        for r, d in sorted(rows[i].items()):
            x, t = 0, []
            if g.code(q, slot, v, r) == 1:
                for level, f in levels[i:]:
                    y, u = push(f, *read(i, r-level, d-1))
                    w = ((min(level, r) << 32)+r-1)//r
                    x += y*w
                    t = add_bounds(t, u, 0, w)
                x, t = finish(x, t, d, 42)
            else:
                for j in reversed(range(1+min(d, (r+v-1)//v))):
                    y, u = read(i+1, r-j*v, d-j)
                    if not (t or u):
                        continue
                    x, t = push(fee, x, t)
                    if rounded:
                        a = PREC-10-factorial(j+1).bit_length()+factorial(j).bit_length()
                        w = rounded_weight(j)
                        assert a >= 0
                    else:
                        a = 0
                        w = ((1 << (32*j))+factorial(j)-1)//factorial(j)
                    x, t = finish((x << a)+y*w, add_bounds(t, u, a, w), d-j, PREC)
            assert x.bit_length() <= (d+1)*plane
            memo[i, r] = x, t
    masks.cache_clear()
    return {r: read(0, r, degree)[0] for r in caps}, peak


def digits(word, bits, degree):
    size = (degree+1)**3
    z = word.to_bytes((size*bits+7)//8, 'little')
    for i in range(size):
        raw = int.from_bytes(z[i*bits//8:((i+1)*bits+7)//8], 'little')
        yield (raw >> (i*bits%8)) & ((1 << bits)-1)


def compare(q, slot, degree, caps, fresh):
    rounded, peak = calculate(q, slot, degree, caps, fresh, True)
    exact, _ = calculate(q, slot, degree, caps, fresh, False)
    count, worst = 0, 10000
    for r in caps:
        xs = digits(exact[r], 53*degree+4, degree)
        ys = digits(rounded[r], WIDTH, degree)
        for i, (x, y) in enumerate(zip(xs, ys, strict=True)):
            n, t = divmod(i, (degree+1)**2)
            s, h = divmod(t, degree+1)
            a, b = x << (UNIT+8*h), y << (42*n+2*s)
            assert b >= a and bool(a) == bool(b)
            if a:
                count += 1
                if b > a:
                    worst = min(worst, (a//(b-a)).bit_length()-1)
    print(q, slot, degree, fresh, len(caps), count, peak, worst, flush=True)
    return count, peak, worst


def projection():
    for degree, width, user, peak in [(8, 448, .58, .80), (12, 640, .78, 1.18)]:
        sample = walk(12, 8, False, [479], degree)[1]
        bits = sample['stride bits']//(53*degree+4)*width
        hours = (user-.46)*827888188508/(3600*bits)
        total = hours+.358+.12946
        stress = .75+(peak-.75)*29854840656/bits
        print('degree', degree, bits, hours, total, (3-total)*3600e6/104496100, stress)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    projection()
    peaks, comparisons = [], []
    for q in range(12, 29):
        data = roots(q)
        for big in range(1+(q > 12)):
            for (slot, far, fresh), caps in data.items():
                if slot < 8 or shared(q, slot, far, fresh, big):
                    continue
                degree = q if big else 12
                key = q, slot, degree, caps, fresh
                if args.all or (q, slot) == (12, 8):
                    result = compare(*key)
                    comparisons.append(result)
                    peaks.append(result[1])
                else:
                    peaks.append(calculate(*key, True, True)[1])
    assert len(peaks) == 111 and max(peaks) == 312
    print('passes', len(peaks), 'peak', max(peaks), 'comparisons', len(comparisons),
          'positive', sum(x for x, _, _ in comparisons), 'relative bits', min(w for _, _, w in comparisons))

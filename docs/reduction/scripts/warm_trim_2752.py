"""Compare exact reverse-order quadrant checks against the full fresh rear words."""
import argparse
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_normal_2752 import calculate, digits, g, roots, schedule, shared


def trimmed(q, slot, caps, flip_s, flip_h):
    size = q//2+2
    bits = 53*q+4
    line = size*bits
    plane = size*line
    levels, rows = schedule(q, slot, q, caps)
    pad = max(104, 32+6*(q-1))
    memo = {}

    def read(i, r, d):
        if r <= 0 or (i < len(levels) and g.code(q, slot, levels[i][0], r) == 0):
            return 1 << (d*plane)
        k, word = memo.get((i, r), (d, 0))
        assert k >= d
        return word >> ((k-d)*plane)

    def push(x, fee, d):
        if not x:
            return 0
        a, b, c, e = fee

        def factors(k):
            return max(a, k*b), b, max(c, k*e), e

        low, high = factors(12), factors(pad)
        z = (x >> (plane*d)) << (plane*d)
        y = 0
        for i in range(4):
            shift = (i%2 ^ flip_h)*bits + (i//2 ^ flip_s)*line
            y += (x*high[i]-z*(high[i]-low[i])) << shift
        return y

    row = (1 << (bits*(size-1)))-1
    sheet = sum(row << (i*line) for i in range(size-1))

    @cache
    def mask(d):
        return sum(sheet << (plane*n) for n in range(d+1))

    for i in reversed(range(len(levels))):
        h, fee = levels[i]
        for r, d in sorted(rows[i].items()):
            x = 0
            if g.code(q, slot, h, r) == 1:
                for v, f in levels[i:]:
                    weight = ((min(r, v) << 32)+r-1)//r
                    x += push(read(i, r-v, d-1), f, d-1)*weight
                x &= mask(d)
            else:
                for j in reversed(range(1+min(d, (r+h-1)//h))):
                    a = factorial(j)
                    w = ((1 << (32*j))+a-1)//a
                    x = (push(x, fee, d-j-1)+read(i+1, r-j*h, d-j)*w) & mask(d-j)
            memo[i, r] = d, x
    mask.cache_clear()
    return {r: read(0, r, q) for r in caps}


def project(word, q, flip_s, flip_h):
    size = q//2+2
    bits = 53*q+4
    buf = bytearray((bits*(q+1)*size**2+7)//8)
    for i, w in enumerate(digits(word, bits, q)):
        if w:
            n, j = divmod(i, (q+1)**2)
            s, h = divmod(j, q+1)
            assert s <= n and h <= n
            if flip_s:
                s = n-s
            if flip_h:
                h = n-h
            if s < size-1 and h < size-1:
                k = ((q-n)*size**2+s*size+h)*bits
                a, b = k//8, (k+bits+7)//8
                other = int.from_bytes(buf[a:b], 'little')
                buf[a:b] = (other | (w << (k%8))).to_bytes(b-a, 'little')
    return int.from_bytes(buf, 'little')


def groups(q, slot, caps):
    if q <= 21 or len(caps) == 1:
        return [caps]
    if q <= 24:
        return [caps[:4], caps[4:]]
    if q == 28 and slot == 11:
        return [caps[:3]+caps[7:], caps[3:4], caps[4:6], caps[6:7]]
    return [caps[i:i+2] for i in range(0, len(caps), 2)]


def inventory():
    totals = [0, 0, 0, 0]
    for q in range(12, 29):
        data = roots(q)
        for big in range(1+(q > 12)):
            degree = q if big else 12
            for (slot, far, fresh), rs in data.items():
                if slot < 8 or shared(q, slot, far, fresh, big):
                    continue
                caps = sorted(rs)
                batches = groups(degree, slot, caps)
                assert sorted(r for b in batches for r in b) == caps
                for offset, parts in [(0, [caps]), (2, batches)]:
                    for batch in parts:
                        _, rows = schedule(q, slot, degree, batch)
                        totals[offset] += 1
                        totals[offset+1] += sum(map(len, rows))
    assert totals == [111, 17154, 141, 19714]
    print('passes and states before and after grouping', totals)


def check(q, slot):
    caps = sorted(roots(q)[slot, False, True])
    exact, _ = calculate(q, slot, q, caps, True, False)
    for s in range(2):
        for h in range(2):
            pieces = {}
            for batch in groups(q, slot, caps):
                slab = trimmed(q, slot, batch, s, h)
                if len(batch) < len(caps):
                    print('batch', q, slot, s, h, batch, hex(sum(slab.values()) % (2**127-1)))
                pieces.update(slab)
            assert set(pieces) == set(caps)
            for r in caps:
                assert pieces[r] == project(exact[r], q, s, h)
            print(q, slot, s, h, len(caps), hex(sum(pieces.values()) % (2**127-1)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--large', action='store_true')
    args = parser.parse_args()
    inventory()
    check(12, 8)
    if args.large:
        for degree in [16, 20, 24]:
            check(degree, 10)
        for date in range(8, 12):
            check(28, date)

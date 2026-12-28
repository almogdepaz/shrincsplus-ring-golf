"""Compare the short shifted basis with exact forward words in the last two slots."""
import argparse
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_normal_2752 import calculate, g, roots, schedule


def shape(q, slot, caps):
    assert (slot == 11 and 17 <= q <= 28) or (slot == 10 and q == 28)
    pad = 32+6*(q-1)
    rare = [v for v, (a, b, c, e) in g.menu(slot, False, 2).items()
            if a > pad*b or c > pad*e]
    minimum = min(rare)
    limit = (max(caps)-1)//minimum
    assert limit == (0 if slot == 11 else 2)
    return 53*q+4, pad, limit


def shifted(q, slot, caps):
    bits, pad, limit = shape(q, slot, caps)
    line = bits*2*(limit+1)
    plane = (q+1)*line
    levels, rows = schedule(q, slot, q, caps)
    memo = {}

    def read(i, r, d):
        if r <= 0 or (i < len(levels) and g.code(q, slot, levels[i][0], r) == 0):
            return 1 << (plane*d)
        k, x = memo.get((i, r), (d, 0))
        assert k >= d
        return x >> ((k-d)*plane)

    def push(x, fee, d):
        if not x:
            return 0
        a, b, c, e = fee
        z = x >> (plane*d)
        assert z.bit_length() <= bits

        def line_term(a, b):
            k = max(a, pad*b)
            fresh = max(a, 12*b)
            result = x*b+((z*(fresh-b+(b << bits))) << (plane*d))
            if k > pad*b:
                rest = x-(z << (plane*d))
                assert not rest or limit
                result += (rest*(k-pad*b)) << (2*bits)
            return result

        return line_term(a, b)+(line_term(c, e) << line)

    for i in reversed(range(len(levels))):
        h, fee = levels[i]
        for r, d in sorted(rows[i].items()):
            x = 0
            if g.code(q, slot, h, r) == 1:
                for v, f in levels[i:]:
                    w = ((min(r, v) << 32)+r-1)//r
                    x += push(read(i, r-v, d-1), f, d-1)*w
            else:
                for j in reversed(range(1+min(d, (r+h-1)//h))):
                    a = factorial(j)
                    w = ((1 << (32*j))+a-1)//a
                    x = push(x, fee, d-j-1)+read(i+1, r-j*h, d-j)*w
            assert x.bit_length() <= (d+1)*plane
            memo[i, r] = d, x
    return {r: read(0, r, q) for r in caps}


def expand(q, x, bits, pad, limit):
    line = bits*2*(limit+1)
    plane = (q+1)*line
    total = 0
    for n in range(q+1):
        level = (x >> ((q-n)*plane)) & ((1 << plane)-1)
        for t in range(limit+1):
            pair = sum(((level >> (i*line+2*t*bits)) & ((1 << (2*bits))-1))
                       << (i*(q+1)*bits) for i in range(q+1))
            assert not pair or t <= max(0, n-1)
            if pair:
                term = pair*(pad+(1 << bits))**max(0, n-1-t)
                total += term << (bits*n*(q+1)**2)
    return total


def check(q, slot):
    caps = sorted(roots(q)[slot, False, True])
    args = shape(q, slot, caps)
    words = shifted(q, slot, caps)
    exact, _ = calculate(q, slot, q, caps, True, False)
    for r, x in words.items():
        assert expand(q, x, *args) == exact[r]
    print(q, slot, len(caps), 2*(args[2]+1), hex(sum(words.values()) % (2**127-1)), flush=True)
    return len(caps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    loads = range(17, 29) if args.all else [17]
    total = sum(check(q, 11) for q in loads)
    if args.all:
        total += check(28, 10)
    print('matched roots', total)

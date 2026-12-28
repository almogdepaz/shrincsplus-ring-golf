"""Upper slot counts and exact packed dot checks for the terminal line recurrence."""

from collections import Counter
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import WIDTHS, scale
from Uniform2754WorkerThreeSixRank import kind
from Uniform2754WorkerThreeSixFlow import incoming
from Uniform2754WorkerThreeWalk import terms


def counts(q):
    r = Counter()
    for k in range(q+1):
        for x in range(q-k+1):
            n = q-k-x
            for tags, outer, inner in ((2, 18, 14), (4, 22, 22)):
                # For the inner batch index c replaces k and rem replaces y.
                gx = tags if x else 1
                ng = gx*(1+tags*n)
                r["outer batches"] += outer*ng
                r["inner batches"] += inner*ng
                zrows = sum((tags if y else 1)*(1 if tags == 2 else 1+tags*(n-y))
                            for y in range(n+1))
                rows = outer*gx*zrows
                r["outer dots"] += rows
                r["outer terms"] += rows*comb(n+2, 2)
                rows = inner*ng*comb(k+2, 2)
                r["inner dots"] += rows
                r["inner terms"] += rows*8*(k+1)
    panel = comb(q+4, 4)+3*comb(q+3, 4)
    windows = sum(comb(3, j)*3**j*comb(q+4-j, 4) for j in range(4))
    print(q, "panel", panel, "example bytes", 16*(7*windows+3*panel))
    return r


def compare(rows, vector):
    n = len(vector)
    assert n and rows and all(len(row) == n for row in rows)
    limit = max(map(max, rows))*max(vector)*n
    bits = max(1, limit.bit_length())
    mask = (1 << bits)-1
    a = sum(v << (bits*(j*n+i)) for j, row in enumerate(rows) for i, v in enumerate(row))
    b = sum(v << (bits*i) for i, v in enumerate(reversed(vector)))
    prod = a*b
    for j, row in enumerate(rows):
        val = sum(x*y for x, y in zip(row, vector))
        assert val == (prod >> (bits*((j+1)*n-1))) & mask
    return len(rows)


def examples(q):
    # Restrict output rows in the large test. Use source coefficients and
    # artificial continuation values, including zeros and widely varying scales.
    checks = Counter()
    for a, mode in ((1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2)):
        rows = []
        for k in range(q+1):
            for e in range(q-k+1):
                l = q-k-e
                if q > 8 and (k, e) not in ((0, 0), (3, 5), (q-1, 0)):
                    continue
                row = [0]*(8*(q+1))
                for h, s, t, v in terms(a, k, e, l, int(mode == 2), int(mode > 0)):
                    assert 0 <= s <= q and 0 <= t < 4 and (s < q or t == 0)
                    row[(h*4+t)*(q+1)+s] += v
                rows.append(row)
        checks["inner"] += compare(rows, [i << (i % 73) for i in range(8*(q+1))])
    for u in WIDTHS:
        for b in (2, 4, 6):
            n = q-3
            rows = []
            bits = 16*q
            for z in range(min(3, n-1)+1):
                for tz in range(4 if z else 1):
                    r = incoming(u, b, n, 1, z, 1, tz, q, bits)
                    rows.append([(r >> (bits*(e+(q+1)*l))) & ((1 << bits)-1)
                                 for l in range(n+1) for e in range(n-l+1)])
            checks["outer"] += compare(rows, [i << (i % 77) for i in range(len(rows[0]))])
    print("tested", q, dict(checks))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    assert all(scale(u, b) == (4096, 1) and kind(u, b) == 4
               for b in range(5, 8) for u in WIDTHS)
    print("upper", dict(sum((counts(q) for q in range(20, 29)), Counter())))
    for load in (8, 28):
        examples(load)

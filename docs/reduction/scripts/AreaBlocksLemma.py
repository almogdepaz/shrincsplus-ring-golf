"""Check the block lemma of docs/reduction/AreaBlocks2752.md on random cases.

For a spot u = (j, x), a start y in [y0, y0 + D) and coefficients with E <= I,

    areaUnits L h y u I E  <=  areaUnits (L + D - 1) h y0 u I E,

where (as in Uniform2754IncompleteAreaFee and Uniform2754IncompletePrefixIntervalStart) layer i
contributes, over the slots a in [0, L*2^i] counted with residueCount (11+i-j) (a - start),
weight E at the two ends a = 0, L*2^i and weight I inside, with
start = (2x-1)*2^(10-j+i) - 2^i*y - 1024.
Run: python3 -I -B docs/reduction/scripts/AreaBlocksLemma.py
"""
import random


def residue(n, d):
    return 2 ** n // 2049 + (1 if d % 2049 < 2 ** n % 2049 else 0)


def start(y, j, x, i):
    return (2 * x - 1) * 2 ** (10 - j + i) - 2 ** i * y - 1024


def units(L, h, y, j, x, I, E):
    total = 0
    for i in range(h):
        N = L * 2 ** i
        s = start(y, j, x, i)
        for a in range(N + 1):
            w = E[j][i] if a in (0, N) else I[j][i]
            total += residue(11 + i - j, a - s) * w
    return total


def main():
    rng = random.Random(2752)
    cases = 0
    for _ in range(20000):
        L = rng.randint(9, 36)
        h = 10 - (L - 1).bit_length()
        D = rng.choice((2, 4, 8))
        if (L + D - 1) * 2 ** (h - 1) > 2048:
            continue
        E = [[rng.randint(0, 50) for _ in range(h)] for _ in range(11)]
        I = [[E[j][i] + rng.randint(0, 50) for i in range(h)] for j in range(11)]
        y0 = rng.randint(0, 2048 - L - D)
        j = rng.randint(0, 10)
        x = rng.randint(0, 2 ** j)
        big = units(L + D - 1, h, y0, j, x, I, E)
        for y in range(y0, y0 + D):
            assert units(L, h, y, j, x, I, E) <= big, (L, h, D, y0, y, j, x)
            cases += 1
    print(cases, 'block comparisons checked')


if __name__ == '__main__':
    main()

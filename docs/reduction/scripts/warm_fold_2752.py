"""Check the high-load fee convolution and count structural work, without a Lean run."""

from collections import Counter
from math import comb, perm
from random import Random


def pack(a, bits):
    return sum(x << (i * bits) for i, x in enumerate(a))


def multiply(a, b, bits):
    bound = min(len(a), len(b)) * max(a) * max(b)
    assert bound < 1 << bits
    return pack(a, bits) * pack(b, bits)


def dot(a, b):
    assert len(a) == len(b)
    bits = max(1, (len(a) * max(a) * max(b)).bit_length())
    return (multiply(a, b[::-1], bits) >> ((len(a)-1)*bits)) % (1 << bits)


def vectors(s, p, early, late):
    # The arrays already include raiseTicket and all lookup keys.
    raw = [0] * (s+p+1)
    for a in range(p+1):
        for h in range(a+1):
            for r in range(h+1):
                e = p-a+s+r
                big = a > 12 or e > 12
                left = early[big][a][h] * comb(h, r) * perm(e-s, r)
                for j in range(e+1):
                    raw[j+h-r] += left * late[big][e][j]
    pairs = []
    for d in range(p+1):
        e = s+p-d
        for big in (False, True):
            rs = [r for r in range(p-d+1) if (d+r > 12 or e > 12) == big]
            if not rs:
                continue
            a = [sum(early[big][d+r][t+r] * comb(t+r, r) * perm(p-d, r)
                     for r in rs) for t in range(d+1)]
            pairs.append((a, late[big][e]))
    bound = sum(min(len(a), len(b)) * max(a) * max(b) for a, b in pairs)
    bits = max(1, bound.bit_length())
    product = sum(multiply(a, b, bits) for a, b in pairs)
    assert pack(raw, bits) == product and max(raw) < 1 << bits
    return [product >> (bits*y) & ((1 << bits)-1) for y in range(s+p+1)]


def bucket(live):
    # q >= 12 and live <= q.
    return live if live <= 5 else 10 if live <= 10 else 11


def check():
    rng = Random(2752)

    def table():
        return [[[rng.getrandbits(97) if (j+n) % 3 else 0 for j in range(n+1)]
                 for n in range(29)] for _ in range(2)]

    early, late = table(), table()
    tested = 0
    for p in range(29):
        for s in range(29-p):
            f = vectors(s, p, early, late)
            g = [rng.getrandbits(768) for _ in f]
            assert dot(f, g) == sum(x*y for x, y in zip(f, g))
            tested += 1
    assert tested == 435
    print("fee convolution and dot products", tested)


def check_rows():
    # Distinct synthetic inputs exercise both guards and the seven-way grouping.
    rng = Random(2752)
    seen = set()
    for q in (12, 17, 24, 28):
        cap = 7 + (q >= 17) + (q >= 24)
        for k in (0, cap-1, cap, cap+1, q):
            for s in {0, k//2, k}:
                for p in {0, (q-k)//2, q-k}:
                    for isolated in (False, True):
                        ys = range(s+p+1)
                        hot = [[rng.getrandbits(88) for y in ys] for c in range(7)]
                        fees = {n: [rng.getrandbits(91) for y in ys]
                                for n in (*range(6), 10, 11)}
                        cache = {n: [dot(f, x) for x in hot] for n, f in fees.items()}
                        raw = folded = 0
                        for j in range(k-s+1):
                            for b in range(min(26, q-k+1)):
                                n = bucket(j+b) if isolated else 0
                                g = k+b+p <= q
                                low = k+b <= cap
                                seen.add((low, g))
                                right = [rng.randrange(83) for _ in range(j+b+1)]
                                late = [rng.randrange(79) for _ in range(7)]
                                warm = [rng.randrange(109) for _ in ys]
                                u, v = rng.randrange(1, 115), rng.randrange(1, 159)
                                for y in ys:
                                    base = (warm[y] if g else 0) if low else u * sum(
                                        late[c]*hot[c][y] for c in range(7))
                                    debt = v * sum(x*hot[min(6, c)][y]
                                                   for c, x in enumerate(right)) if g else 0
                                    raw += fees[n][y] * (base+debt)
                                if low and g:
                                    folded += dot(fees[n], warm)
                                for c in range(7):
                                    pool = sum(right[6:]) if c == 6 else (
                                        right[c] if c < len(right) else 0)
                                    folded += cache[n][c] * ((0 if low else u*late[c])
                                                              + (v*pool if g else 0))
                        assert raw == folded
    assert len(seen) == 4
    print("synthetic row guard cases", len(seen))


def check_shift():
    from math import factorial
    rng = Random(2752)
    for k in range(29):
        labels = 7
        data = [[rng.getrandbits(128) for _ in range(labels)] for j in range(k+1)]
        fac = factorial(k)
        a = [factorial(k-j)*x for j, row in enumerate(data) for x in row]
        b = [fac//factorial(i) if t == 0 else 0 for i in range(k+1) for t in range(labels)]
        bits = max(1, ((k+1)*max(a)*fac).bit_length())
        product = pack(a, bits)*pack(b, bits)
        for s in range(k+1):
            for t in range(labels):
                expected = sum(perm(k-j, s)*data[j][t] for j in range(k-s+1))
                index = (k-s)*labels+t
                assert product >> (index*bits) & ((1 << bits)-1) == fac*expected
    print("falling factorial transforms", 29)


def check_envelope():
    # Compare the original six indices with the reduced keys, including
    # the tail where riseAt receives zeros. Use distinct synthetic signals.
    rng = Random(2752)
    for q in range(12, 29):
        cap = 7 + (q >= 17) + (q >= 24)
        seen = set()
        for k in range(cap+1):
            for j in range(k+1):
                for b in range(cap-k+1):
                    for s in range(k-j+1):
                        for p in range(q-k-b+1):
                            n, h, x = s+p, j+b, k-j-s
                            seen.add((n, h, x))
                            assert q-k-b-p == q-n-h-x
                            assert x+h <= cap
        assert seen == {(n, h, x) for n in range(q+1) for h in range(cap+1)
                        for x in range(cap+1) if x+h <= min(q-n, cap)}
        for n, h, x in seen:
            signal = [rng.getrandbits(128) for _ in range(q-n-h-x+1)]
            def slope(values):
                return max([0] + [(a-values[0])//((1 << i)-1)+1
                                  for i, a in enumerate(values) if i and a > values[0]])
            assert slope(signal) == slope(signal+[0]*n)
    print("thermal key domains", 17)


def reduced(q):
    cap = 7 + (q >= 17) + (q >= 24)
    out = Counter()
    for k in range(q+1):
        hi = min(25, q-k)
        for j in range(k+1):
            out["late"] += 16 * max(0, hi-max(0, cap-k+1)+1)
            for p in range(q-k+1):
                out["debt"] += 16 * (min(hi, q-k-p)+1)
        out["transforms"] += 15 * 30 * (q-k+1)
    for n in range(q+1):
        out["hot_y"] += n+1
        for h in range(min(q-n, cap)+1):
            for x in range(min(cap, q-n)-h+1):
                out["warm_y"] += n+1
                out["warm_l_y"] += (n+1)*(q-n-h-x+1)
    return out


def work(q):
    cap = 7 + (q >= 17) + (q >= 24)
    out = Counter()
    peak = (0, 0, 0)
    for k in range(q+1):
        hi = min(25, q-k)
        cell = Counter()
        for s in range(k+1):
            nkey = 14 + 2 * len({bucket(live) for live in range(k-s+hi+1)})
            for p in range(q-k+1):
                width = s+p+1
                jb = (k-s+1) * (hi+1)
                low = (k-s+1) * max(0, 1+min(hi, cap-k, q-k-p))
                cell["raw"] += 16 * jb * width
                cell["low_y"] += 16 * low * width
                cell["jb"] += 16 * jb
                cell["fee_digits"] += nkey * width
                cell["old_oneFee"] += 16 * jb * width * (p+1) * comb(p+2, 2)
                cell["front_terms"] += comb(p+3, 3)
                # Count a second product where d+r crosses 12 with e <= 12.
                extra = max(0, min(p, 12) - max(0, s+p-12) + 1) if p > 12 else 0
                cell["products"] += nkey * (p+1+extra)
                cell["dots"] += nkey * 7
        peak = max(peak, (cell["raw"], q, k))
        for name, value in cell.items():
            out[name] += 15 * value
    return out, peak


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    check_rows()
    check_shift()
    check_envelope()
    total = Counter()
    reduced_total = Counter()
    peak = (0, 0, 0)
    for load in range(12, 29):
        counts, current = work(load)
        total.update(counts)
        reduced_total.update(reduced(load))
        peak = max(peak, current)
    print("loads 12 to 28", dict(total))
    print("factored", dict(reduced_total))
    print("peak raw per mask, q, k", peak)
    print("load 28", dict(work(28)[0]))

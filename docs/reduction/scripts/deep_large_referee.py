"""Exact rounding and coverage checks for the direct large-load calculation."""
import sys
from contextlib import ExitStack
from unittest.mock import patch
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLarge as large


def terminal():
    """Compare Fold.compatible with the output addresses in PrefixFold.cpp."""
    multiplicity = [0, 0, 0]
    # Only the condition j % 4 == 0 matters at the terminal layer.
    for q in range(29, 46):
        for first in (False, True):
            for a in range(q+1):
                for c in range(a+1):
                    for f in range(16):
                        x = int(bool(f & 8) or c != 0)
                        y, z = (f >> 2) & 1, (f >> 1) & 1
                        lo, hi = min(a, x+y+first*z), min(a, x+y+z)
                        lean = {(h, m) for h in range(4) for m in range(2)
                                if lo <= h <= hi and m <= min(first * (f & 1), a-h)}
                        base = int(bool(c or f & 8)) + bool(f & 4)
                        high = base + bool(f & 2)
                        index = a + (q+1)*c
                        addresses = []
                        for h in range(min(a, high if first else base), min(a, high)+1):
                            addresses.append(8*index + 2*h)
                            if first and f & 1 and h < a:
                                addresses.append(8*index + 2*h + 1)
                        assert len(lean) == len(addresses) <= 2
                        assert {(c, a, h, m) for h, m in lean} == {
                            (i//8//(q+1), i//8%(q+1), i//2%4, i%2) for i in addresses
                        }
                        multiplicity[len(lean)] += 1
    print("Terminal multiplicities", multiplicity)


def audit():
    """Reconstruct the support, exceptional tails and extra guard allowances."""
    from math import comb
    from collections import Counter
    from re import findall

    weights = large.early.weights()
    bank = findall(r"then \[([0-9, ]+)\]", large.deep.data("Alias29Pooled.lean"))
    zm = 2**18 * 4992 * 2160 - 36 * 614407 - 512 * (36 * 82 + 4992 * 12)
    scale = F(39 * 135 * 255**15 * (2**62 // 255**6) * 4002, 2**48)
    counts = Counter()
    for k, top in enumerate((68, 72, 73)):
        u = 16 << k
        pool = list(map(int, bank[k].split(",")))
        cap = scale * (745, 820, 828)[k] / (29 * zm)
        for q in range(29, top + 1):
            common = F(pool[q], 2**200)
            pos = (299520, 105984, 3200)[k] << 18
            assert weights[u, q] == (10**6 << 20) * pos * common * cap > 0
            a, b = (34, 19) if q < 46 else (30, 16)
            spill = (F(comb(q, a), u**a) + F(comb(q, b), (16*u)**b)
                     + F(10 * comb(q, 13), 2048**13) + F(11 * comb(q, 15), 1024**15))
            model = large.blocks if q < 46 else large.early.sweep
            assert spill == model.spill(u, q) and 0 <= spill < 1
            for j in range(44):
                counts["hs" if q >= 46 else "he" if j < 26 else "hm" if j < 36 else "hf"] += 1
    assert counts == dict(hs=3432, he=1326, hm=510, hf=408)

    gaps = []
    for q in range(29, 46):
        K = large.sieve.known(q)
        for h in range(2, 7):
            limit = max(K[i+10+h] for i in range(26)) + q * (2**h - 1)
            assert limit == large.sieve.caps(q)[h-2]
            for j in range(26, 36):
                r = min(h, 36-j)
                actual = 2**(h-r) * (K[j+10+r] + q * (2**r-1))
                gaps.append(limit - actual)
    assert len(gaps) == 850 and min(gaps) >= 0
    print("Date counts", counts, "cap minimum slack", min(gaps), "equalities", gaps.count(0))

    for triple in (True, False):
        D = large.arcs.allowances(triple)
        assert D[9] == 0 and D[10] == (7 if triple else 13)
        for n in range(9, 19):
            if n == 9:
                need = max(F(2**(i+3)-1) * (1 if triple else min(1, F(13, 2**(i+2)-1)))
                           for i in range(2 if triple else 6))
            elif n == 10:
                need = F(10) if triple else 22 + 26 * F(31, 15)
            else:
                need = D[n] + 3 * (n-11 in range(2 if triple else 6))
            add = large.extra(44-n, triple)
            assert D[n] + add - 1 < need <= D[n] + add

    bill = F(5284316 + 390492639 + 9286386 + 114961936, 2**20)
    assert bill == F(520025277, 2**20)
    assert F("495.934750") < bill < F("495.934751") < F("495.935") < F("1012.982")
    print("Bill", bill, "margin to booking", F("1012.982") - bill)


def replay(part):
    weights = large.early.weights()
    assert set(weights) == {(16 << k, q) for k, top in enumerate((68, 72, 73))
                            for q in range(29, top + 1)}
    large.check()
    seen = []

    def checked(value):
        assert isinstance(value, (int, F))
        v = F(value)
        t = ceil(v)
        assert 0 <= v and t - 1 < v <= t
        seen.append((v, t))
        return t

    # Intercept only the final conversions to ticks in the price drivers.
    modules = (large.guard, large.deep) if part == "end" else (large,)
    driver = {"early": large.first, "middle": large.middle, "end": large.last}[part]
    with ExitStack() as stack:
        for module in modules:
            stack.enter_context(patch.object(module, "ceil", checked))
        cost = driver(weights)
    count, expected = {"early": (129, 395776955), "middle": (51, 9286386),
                       "end": (408 * 9, 114961936)}[part]
    assert len(seen) == count and sum(t for _, t in seen) == cost == expected
    if part == "early":
        by_width = {}
        pairs = sorted((q, u) for u, q in weights)
        for (q, u), (v, t) in zip(pairs, seen, strict=True):
            key = u, q >= 46
            by_width[key] = by_width.get(key, 0) + t
        assert [by_width[u, True] for u in (16, 32, 64)] == [1199707, 4037459, 47150]
        assert [by_width[u, False] for u in (16, 32, 64)] == [211675572, 177127020, 1690047]
    elif part == "end":
        # Guard.templates bounds the last four degrees by 1 + 2^(44-j).
        for i, (v, t) in enumerate(seen):
            date = 36 + (i // 9) % 8
            label = 3 + i % 9
            assert (v == t) == (v == 0) == (label > 1 + 2**(44-date))
    raw = sum(v for v, _ in seen)
    assert cost - count < raw <= cost
    print(part, count, cost, "raw floor at 1e-6 tick", int(raw * 10**6),
          "exact ceilings", sum(v == t for v, t in seen))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    terminal()
    audit()
    for part in sys.argv[1:] or ["early", "middle", "end"]:
        if part != "check":
            replay(part)

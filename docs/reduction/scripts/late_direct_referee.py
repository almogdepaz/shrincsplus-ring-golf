"""Cross-check late operator normalizations, pair lists, cuts and ledger arithmetic."""

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLateSat as sat


def reference(h, g, length, age, y, z, ty, tz):
    # NatGrid.band and Sat.rates, for reachable tags.
    def band(a, v):
        return (0 if a == 2 and v != 4 else v*h, h if a == 3 else v*h)

    def cohort(a, tag, count):
        return [band(a, 2**tag if j == 0 else 1) for j in range(count)]

    if age == 1:
        assert y == 0
        marked = [band(0, 4)]*min(z, 1) + cohort(3, 2, max(z-1, 0))
    else:
        marked = cohort(2, ty, y) + cohort(3, 2 if age == 2 else tz, z)
    return marked + [(g, g)]*(length-y-z)


def rates():
    for b in range(2, 11):
        for u in (16, 32, 64):
            g, d = sat.grid(u, b)
            assert d % 2048 == 0 and d > 0
            c = {2: 1, 3: 2, 4: 32}.get(b)
            want = (1 + (Fraction(1, c*(u-1)) if c else Fraction(0)))/4096
            assert Fraction(g, d) == want <= Fraction(*sat.grid(16, b))
            assert sat.index(u, b) == sat.index(16, b)
    rows = 0
    # Equality is structural in the two symbols h=D/2048 and g=num.
    h, g = 37, 53
    for length in range(29):
        for y in range(length+1):
            for z in range(length-y+1):
                for age, ty, tz in product((1, 2, 3), (0, 2), (0, 2)):
                    if age == 1 and y:
                        continue
                    want = reference(h, g, length, age, y, z, ty, tz)
                    assert sat.I.bands(h, g, length, age, y, z, 3*ty+9*tz) == want
                    rows += 1
    print("age and pair-list cases", rows)


def cuts():
    checks = 0
    for n in range(7, 29):
        for k in range(n+1):
            r = n-k
            # Packed.pool has equal coordinates. Re-expand the binomial merge.
            h = 2
            pairs = [(4*h, 4*h)]*min(r, 2)+[(h, h)]*max(r-2, 0)
            both = sat.I.triangle(pairs, r)
            merged = sat.I.pooled(h, 1, r, r)
            for d, row in enumerate(both):
                assert row == [comb(d, e)*merged[d] for e in range(d+1)]
                for b in range(11):
                    cut = n+1 if b == 0 else max(0, 11-k)
                    assert (d >= cut) == (b > 0 and k+d > 10)
                    checks += 1
    print("pooled degree and cut cases", checks)


def ledger():
    extra = 16_334_585 + 89_609_654 + 384_789_314
    for hi in (652_781_403, 667_405_745, 707_275_168):
        total = hi+extra
        assert total <= 1144*2**20
        print("high, late, remaining ticks", hi, total, 1144*2**20-total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rates()
    cuts()
    ledger()

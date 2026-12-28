"""Finite geometry checks for the middle First row in DeepMiddle.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLarge as large
from Uniform2754WorkerThreeEarlyWave import known

MOD = 2049


def images(site, turns):
    current = {site}
    for _ in range(turns):
        current = {(2*x+b) % MOD for x in current for b in (0, 1)}
    return current


def bands():
    # Generate the guard offsets directly from a common depth-two child.
    guard = {x for x in range(1, MOD) if images(x,2) & images(0,2)}
    assert guard == {d % MOD for d in (-1024,-513,-512,512,513,1024)}
    heads = {(x+off) % MOD for x in images(1,8) for off in guard}
    assert images(1,8) == set(range(256,512))
    by_age = {}
    checked = 0
    for age in range(9):
        for x in range(2**age+1):
            if age >= 6 and x in (0, 2**age):
                continue
            checked += 1
            dest = images(1024+x,8-age)
            if age == 8:
                assert not dest & (heads | images(1,8))
            if heads & dest:
                assert x == 0 and age <= 5
                by_age[age] = 2**(3+age)-1
    assert checked == 514
    assert max(v for a,v in by_age.items() if a <= 1) == 15
    assert max(v*min(1,F(13,2**(a+2)-1)) for a,v in by_age.items()) == F(403,15)

    # An exit starts at displacement one in either orientation.
    displacements = {1, MOD-1}
    for lag in range(1,11):
        displacements = {(2*x+b) % MOD for x in displacements for b in (-1,0,1)}
        assert bool(guard & displacements) == (lag >= 9)


def families():
    # Find a cell of multiplicity one for each retained interval.
    tiles = {}
    for age in range(6):
        for x in range(2**age+1):
            if age >= 3 and x not in (0,2**age):
                continue
            half = 2**(8-age)
            a, b = max(0,(2*x-1)*half), min(512,(2*x+1)*half)
            tiles[age,x] = ((1 << (b-a))-1) << a
    result = []
    for m in range(len(tiles)+1):
        for sites in combinations(tiles,m):
            if (0,0) in sites and (0,1) in sites:
                continue
            once = twice = 0
            for z in sites:
                twice |= once & tiles[z]
                once |= tiles[z]
            if all(tiles[z] & ~twice for z in sites):
                result.append((sites,m == 3 and once == (1 << 512)-1))
    assert len(result) == 479 and sum(full for _,full in result) == 3
    return tiles, result


def ten():
    tiles, lists = families()
    reach = {z:images(1024+z[1],9-z[0]) for z in tiles}
    incident = {frozenset(z for z in tiles if y in reach[z]) for y in range(MOD)}
    best = [F(0),F(0)]
    for sites, full in lists:
        for triple in ((False, True) if full else (False,)):
            for donors in incident:
                price = F(0)
                for a,x in donors.intersection(sites):
                    discount = F(1)
                    if not triple:
                        if x == 0:
                            discount = min(1,F(13,2**(a+2)-1))
                        elif x == 2**a:
                            discount = min(1,F(7,2**(a+1)-1))
                    price += (2**(a+2)-1)*discount
                best[triple] = max(best[triple],price)
    assert best == [22,10]
    ratios = []
    for age in range(3,9):
        hits = Counter(y for x in range(1,2**age) for y in images(1024+x,9-age))
        assert max(hits.values()) == 1
        ratios.append(F(2**(age+2)-1,2**(age+1)-1))
    assert max(ratios) == F(31,15)


def check():
    bands()
    ten()
    for triple in (False,True):
        for n in range(9,19):
            if n == 9:
                add = 15 if triple else ceil(F(403,15))
            elif n == 10:
                add = 10-7 if triple else ceil(22+26*F(31,15)-13)
            else:
                add = max(3 if n-2-z == 9 else 0 for z in range(2 if triple else 6))
            assert large.extra(44-n,triple) == add
    gap = []
    for q in range(29,46):
        K = known(q)
        assert K[46] == q
        for j in range(26,36):
            for h in range(2,7):
                step = min(h,36-j)
                bound = K[j+10+step]
                for level in range(step):
                    bound += q << level
                bound <<= h-step
                cap = max(K[i+10+h] for i in range(26)) + q*(2**h-1)
                assert cap == large.sieve.caps(q)[h-2] and bound <= cap
                gap.append(cap-bound)
    assert len(gap) == 850 and min(gap) == 14
    print("Guard and exit additions agree. Cap tests",len(gap),"minimum slack",min(gap))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()

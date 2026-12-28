"""Lower bound for the attempt moment with lower trees executed before the owner."""

import ast
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts/budget2752"))
from shapes2752 import HT, full, leaf, level, out, valid

SCALE = 10**36
R = 1 + Q(296, 10**8)
LOSS = Q(1, 10000)
C = Q(1, 64000)


def power(base, k, upper):
    def rnd(x):
        n, d = x.numerator*SCALE, x.denominator
        return Q((n + (d-1 if upper else 0)) // d, SCALE)
    y = Q(1)
    while k:
        if k % 2:
            y = rnd(y*base)
        base = rnd(base*base)
        k //= 2
    return y


def owner():
    a = full(leaf(5), 25)
    b = full(a, 616)
    c = level(b, 256, 1183)
    d = level(c, 512, 2319)
    e = level(d, 512, 9667)
    return level(e, 128, 722181)


@cache
def reads(t, slope, w):
    if t[0] == "leaf":
        return Q(0)
    _, m, n, _, a, b = t
    assert out(a) == out(b) == n
    z = slope * (Q(1, m) + Q(1, 2**119))

    def side(child, right):
        special = m == 1 if w == 8 else child[0] == "leaf"
        cost = w if special else 1
        den, num = z.denominator, z.numerator
        acc = 0
        c = Q(1, n)
        for i in range(n):
            v = min(den, num*i*(i+right))
            acc += den-v
            if i and v*c.denominator > c.numerator*den*i:
                c = Q(v, den*i)
        return cost*Q(acc, den) + reads(child, c, w)

    return side(a, 0) + side(b, 1)


def reprice(z, sr, reject, levels):
    import strict2752 as tariff

    acc, wt, zr = tariff.acceptance(5713), tariff.WT, tariff.ZR
    s = [Q(x, 10**10) for x in sr]
    rate = [Q(1, 2**b)+Q(x, 10**7)**14 for b, x in zip(tariff.BITS, reject)]
    f = [r*z[8+i]*(z[12+i] if i < 3 else 1) for i, r in enumerate(rate)]
    a = [0]+[s[i]*z[3+i] for i in (1, 2, 3)]
    avg = sum(x*y for x,y in zip(wt, z[1:4]))
    full = a[1]*a[2]*a[3]
    leaves = [1]+[power(R, n, False) for n in (570411, 917683, 570411)]
    print("full upper success factor", float(full), "leaf divisor", float(leaves[1]**2*leaves[2]))

    def price(kind, old=True, multiplier=Q(1)):
        v = Q(1)
        for j in reversed(range(26)):
            y = v
            tail = a[2]*(a[3]*z[7]+f[3]*y)+f[2]*y
            repeat = z[15]*z[8]*(z[9]*(tail+z[13]*y)+z[12]*y)
            if kind == "sheet":
                fresh = avg*(s[0]*(a[1]*tail+f[1]*y)+f[0]*y)
            else:
                d = {"reverse": [1]*4, "leaves": leaves, "all": a}[kind]
                retry = avg*f[0]
                for i in (1, 2, 3):
                    retry = (a[i]*retry + f[i])/d[i]
                fresh = full*avg*s[0]*z[7] + multiplier*retry*y
            rhs = zr*acc*(fresh + (Q(j*36, 2160*4992*512)*repeat if old else 0))
            slope = zr*(1-acc+acc*Q(j*6, 2160))
            assert 0 <= slope < 1
            raw = rhs/(1-slope)
            v = Q(max(10**6, -(-raw.numerator*10**6//raw.denominator)), 10**6)
            if kind == "sheet":
                assert v == Q(levels[j], 10**6)
        return z[0]*zr*v

    for kind in ("sheet", "reverse", "leaves", "all"):
        print(kind, float(price(kind)))
    print("reverse without old", float(price("reverse", False)))
    for k in (900, 6, 5):
        print("retry per mille", k, float(price("reverse", multiplier=Q(k, 1000))))
    print("same suffix cap", float(Q(36, 2160*4992*512)), "same last cap", float(Q(6, 2160)))
    assert price("reverse", False) > 100000 > 65536 > price("leaves")
    assert price("reverse", multiplier=Q(9, 10)) > 65536


def main():
    sheet = (ROOT / "src/Uniform2752StrictSheet.lean").read_text()
    bridge = (ROOT / "src/Uniform2752BridgeStrict.lean").read_text()
    rows, levels = (ast.literal_eval(re.search(rf"^  {key} := (\[.*\])$", sheet, re.M)[1])
                    for key in ("ws", "U"))

    def seq(key):
        tail = bridge.split("\n  " + key + " := fun", 1)[1]
        line = re.split(r"\n  [A-Z]+ :=|\n\n", tail, maxsplit=1)[0]
        nums = list(map(int, re.findall(r"=> (\d+)", line)))
        assert len(nums) == 4
        return nums

    nx, ns, offers, sr, reject = map(seq, ("NX", "NS", "O", "SR", "Q"))
    assert 16*234063 > 3744996 and power(R, 234063, True) < 2
    z = [Q(e << b, 10**12) for _, b, _, _, e in rows]
    reprice(z, sr, reject, levels)
    u = Q(levels[1], 10**6)
    upper = z[7]
    for i in (3, 2, 1, 0):
        rate = Q(1, 2**[19, 23, 28, 34][i]) + Q(reject[i], 10**7)**14
        f = (1 if i == 3 else z[12+i])*z[8+i]*rate
        upper = Q(sr[i], 10**10)*(z[3+i] if i else 1)*upper + f*u
    target = z[1]*upper
    assert target < 15514
    lower = Q(1)
    for i, tree in enumerate([owner()] + HT):
        n = offers[i]
        assert n == out(tree) and valid(tree)
        h = Q((2**24//131)*ns[i], 2**144)
        y = (1-h)*R
        assert 0 < y < 1
        mass = R*h*(1-power(y, n, True))/(1-y)
        if i == 0:
            mass += u*power(y, n, False)
        assert R*h <= mass*C and n*C >= 1
        refused = Q(nx[i]-ns[i], nx[i])**14
        assert refused * power(R, n, True) * u < Q(1, 10**25)
        read = reads(tree, C, (8, 1, 2, 2)[i])
        cap = (56890, 186716, 203040, 202128)[i]
        assert 0 < read <= cap and 1+(R-1)*cap < 2
        fixed = (780143, 570411, 917683, 570411)[i]
        factor = power(R, fixed, False)*(mass*(1+(R-1)*read-2*LOSS) - Q(2, 10**25))
        assert factor > 0
        lower *= factor
        print(i, "mass", float(mass), "mean reads floor", int(read), "factor", float(factor))
    print("raw lower", float(lower), "sheet", float(target))
    assert lower > 16000 > 15514 > target


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()

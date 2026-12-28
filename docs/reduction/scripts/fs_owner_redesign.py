"""Rational checks for the extended-search proposal in FSOwnerRedesign2752."""

import ast
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fs_owner_order import ROOT, power
import strict2752 as t


def check(b, n, target, m, z, f, e):
    """Uniform2752CapCheck.byModulus with T = target - 1."""
    s, d = 2**160, 4096
    assert b > 0 and 1 <= z <= d and 2*m <= (f+1)*d
    a, y, p = s, s*m//d+1, 0
    for j in range(f+1):
        x = h = s
        for k in range(1, f+1):
            h = h*y//(s*k)+1
            x += h
        p += (a*(x+h)//s+1)*(1+(j == f))
        a = a*m//(d*(j+1))+1
        y = y*z//d+1
    low = u = s
    for j in range(1, n+1):
        u = u*b*m//(d*j)
        low += u
    v = s
    for _ in range(b):
        v = v*p//s+1
    assert (v*s << (12*(target-1)+e+10)) <= 1023*z**(target-1)*low**2


def profiles():
    for row in [
        (128, 12250, 1150000, 754068, 4068, 373, 40),
        (512, 2640, 12250, 29669, 3826, 95, 40),
        (512, 1250, 2640, 12814, 3680, 95, 29),
        (256, 616, 1250, 12960, 3630, 95, 17),
        (16, 162, 1250, 84098, 3810, 95, 24),
        (124, 11800, 1100000, 747027, 4068, 369, 40),
        (512, 2540, 11800, 25827, 3898, 95, 25),
        (512, 1214, 2540, 12081, 3719, 95, 19),
    ]:
        check(*row)
    assert Q(3, 2**40)+Q(4, 2**29)+Q(8, 2**17) < Q(1, 2**13)
    assert Q(1, 2**40)+Q(2, 2**25)+Q(4, 2**19)+Q(23600*124, 2**120) < Q(1, 2**13)


def counts(rows):
    def slots(c):
        return sum((2 << i)*v for i, v in enumerate(c))

    def pairs(c):
        return slots([n*(n-1)//2 for n in c])

    for i, tail in enumerate(([616], [162, 274], [162, 77, 211])):
        w = 16 << i
        k = (25, 17, 15)[i]
        c = [12250, 2640, 1250, *tail]
        j = slots(c[:-1])
        first = slots(c)+w*8*(2*k+20)
        end = 0x104000+72*slots(c)
        assert end <= 0xfcf000 and pairs(c) < 2**30
        fixed = (780143, 793974, 807293)[i]
        assert fixed+97+first+j <= rows[i+1][0]+100000
        print(w, first, j, first+j+1150000, hex(end))
    c = [11800, 2540, 1214, 448, 293, 129, 74, 64, 8]
    hard = 2*slots(c)-4096
    end = 0xc0000+72*slots(c)
    assert hard+1 <= 200000 and end < 0xfcf000 and pairs(c) < 2**29
    print("HT0", hard, hard+1100000+570411, hex(end))


def total(a, f, z, log):
    acc = t.acceptance(5713)
    cap = [1, t.witness(1870411, False), z[10], z[11]]
    m = Q(6, 2160)
    same = [m*Q(6, 4992*512), m/512, m]
    assert max(z[1:4]) <= Q(6, 5)*sum(x*y for x, y in zip(t.WT, z[1:4]))
    v = Q(1)
    for j in reversed(range(26)):
        y = z[7]
        for i in range(4):
            y = a[i]*y+f[i]*v
        if log:
            paid = z[7]
            for i in range(3):
                paid = a[i]*paid+f[i]*v
                term = paid*same[i]*Q(6, 5)
                for k in range(i+1, 4):
                    term *= cap[k]
                y += j*term
        gap = 1-t.ZR*(1-acc+acc*Q(j, 360))
        assert gap > 0
        raw = t.ZR*acc*y/gap
        v = Q(-(-raw.numerator*10**6//raw.denominator), 10**6)
        assert v >= 1
    return z[0]*t.ZR*v


def partial(a, f, z, avg):
    acc = t.acceptance(5713)
    for full in (False, True):
        d = [1, 1, a[2], a[3]] if full else [
            1, 1, power(1+Q(296, 10**8), 917683, False),
            power(1+Q(296, 10**8), 570411, False)]
        v = Q(1)
        for j in reversed(range(26)):
            tail = a[2]*(a[3]*z[7]+f[3]*v)+f[2]*v
            repeat = z[15]*z[8]*(z[9]*(tail+z[13]*v)+z[12]*v)
            y = a[0]*z[7]
            retry = avg*f[0]*z[12]
            for i in range(1, 4):
                y *= a[i]
                retry = (a[i]*retry+f[i]*(z[12+i] if i < 3 else 1))/d[i]
            y += retry*v+Q(j*36, 2160*4992*512)*repeat
            raw = t.ZR*acc*y/(1-t.ZR*(1-acc+acc*Q(j, 360)))
            v = Q(-(-raw.numerator*10**6//raw.denominator), 10**6)
        ans = z[0]*t.ZR*v
        print("partial full" if full else "partial leaves", float(ans))
        assert ans > 65553


def main():
    sheet = (ROOT / "src/Uniform2752StrictSheet.lean").read_text()
    bridge = (ROOT / "src/Uniform2752BridgeStrict.lean").read_text()
    rows = ast.literal_eval(re.search(r"^  ws := (\[.*\])$", sheet, re.M)[1])
    profiles()
    counts(rows)

    def seq(key):
        tail = bridge.split("\n  " + key + " := fun", 1)[1]
        line = re.split(r"\n  [A-Z]+ :=|\n\n", tail, maxsplit=1)[0]
        nums = list(map(int, re.findall(r"=> (\d+)", line)))
        assert len(nums) == 4
        return nums

    ns, sr, reject, old = map(seq, ("NS", "SR", "Q", "O"))
    z = [Q(e << b, 10**12) for _, b, _, _, e in rows]
    avg = sum(x*y for x, y in zip(t.WT, z[1:4]))
    a = [Q(x, 10**10)*y for x, y in zip(sr, [avg, *z[4:7]])]
    f = [z[8+i]*(Q(1, 2**t.BITS[i])+Q(reject[i], 10**7)**14) for i in range(4)]
    assert sum(t.WT) == 1
    partial(a, f, z, avg)
    for i, n in enumerate((1150000, 1100000)):
        cost = avg*t.witness(1250000, False) if i == 0 else t.witness(1870411, False)
        loss = (Q(39, 2**36)+Q(1, 2**79), Q(1, 2**33)+Q(1, 2**85))[i]
        miss = 1-Q(128070*ns[i], 2**144)
        veto = Q(reject[i], 10**7)**14
        short = Q(1, 2**t.BITS[i])
        assert loss+power(miss, old[i], True)+veto < short
        rate = loss+power(miss, n, True)+veto+short/8192
        assert rate < Q((9039, 8241)[i], 10000)*short
        a[i] += cost*short
        f[i] = cost*rate
        print(i, "rate", float(rate), "success", float(a[i]), "failure", float(f[i]))
    answer = total(a, f, z, False)
    print("extended", float(answer))
    assert answer < 65487
    answer = total(a, f, z, True)
    print("exact failure log", float(answer))
    assert answer < Q(65505499, 1000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()

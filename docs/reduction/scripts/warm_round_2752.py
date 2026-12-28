"""Upward block rounding on the same fee and two prices as WarmDirectCash2752."""
from fractions import Fraction
from math import comb, factorial, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuRank as rank
import Uniform2754WorkerThreeMenuRows as menu
import Uniform2754WorkerThreeMoments as moments
import warm_fold_2752 as fold


def inputs():
    front, rear = [], []
    for high in (False, True):
        a = menu.first(28, 0, 13, 0, high).copy()
        if high:
            for d in range(1, 4):
                a |= menu.first(28, d, 13, 0, high)
        b = menu.rear(28, 15, 28, 2, high)
        front.append([[a[u,0,h] << (42*(28-u)) for h in range(u+1)] for u in range(16)])
        rear.append([[b[e,4,i] << (42*(28-e)) for i in range(e+1)] for e in range(20)])
    return front, rear


def payout(n, m, j):
    m = min(n, m)
    return sum(comb(m,i)*4**i*comb(n-m,j-i)*2**(j-i) for i in range(min(m,j)+1))


def quotes(b):
    # For mask 15 the full subset has sign +1. Its first form is zero,
    # hence every positive j contribution vanishes.
    den = rank.R * (16*rank.R)**b * 4096**b
    hist = rank.hist()[15]
    assert all(x == 0 for x,y,z in hist)
    rows = []
    for h in range(b+1):
        w = sum(f*y**(b-h)*z**h for (x,y,z),f in hist.items())
        row = []
        for _ in range(b+1):
            w, x = divmod(w, rank.X)
            a = (rank.Q*x+den-1)//den
            shift = max(0, a.bit_length()-25)
            row.append(((a+(1<<shift)-1)>>shift)<<shift)
        assert not w
        rows.append(row)
    return [[sum(op(col) for i,col in enumerate(zip(*rows)) if min(i,6)==c)
             for c in range(7)] for op in (sum,max)]


def prices(initial):
    bills = [quotes(b) for b in range(16)]
    g = [[],[]]
    for p in range(16):
        for group in range(2):
            row = [0]*(5+p)
            for c,base in enumerate(initial+[[moments.DEN]+[0]*28]):
                n = 24-p-c
                w = sum(payout(15,2,b)*payout(15-b*group,3,p)*bills[b][group][c]
                        for b in range(16-group*p))
                for _ in range(n):
                    base = [2048*x+8*y for x,y in zip(base,base[1:])]
                for i in range(len(row)):
                    row[i] += base[i]*w*perm(13,4)*factorial(p) << (11*(28-n+24-p))
            g[group].append(row)
    return g


def squeeze(block, bits, top=False):
    data = [x.bit_length() for rows in block for row in rows for x in row if x]
    d = max(0, (max if top else min)(data, default=0)-bits)
    return d, [[[(x+(1<<d)-1)>>d for x in row] for row in rows] for rows in block]


def dots(front, rear, dual):
    f = [fold.vectors(4,p,front,rear) for p in range(16)]
    fee = max(map(sum,f)).bit_length()
    dot = (sum(map(sum,f))*max(x for rows in dual for row in rows for x in row)).bit_length()
    values = [sum(x*y for xs,ys in zip(f,rows) for x,y in zip(xs,ys)) for rows in dual]
    return fee, dot, values


def check(front, rear, dual):
    _, _, expected = dots(front,rear,dual)
    assert [x.bit_length() for x in expected] == [6584,6584]
    bound = sum(perm(h,r)*comb(28-a+r,r)
                for a in range(29) for h in range(a+1) for r in range(h+1))
    assert bound*1653000 < 2**122
    for bits in (128,160,170):
        a, left = squeeze(front,bits,True)
        b, right = squeeze(rear,bits,True)
        c, prices_up = squeeze(dual,bits,True)
        fee, dot, values = dots(left,right,prices_up)
        errors = [Fraction(x << (a+b+c),target)-1 for x,target in zip(values,expected)]
        assert min(errors)>=0 and dot<=122+3*bits
        if bits == 170:
            assert max(errors)<Fraction(5,10**16)
        print("top",bits, (a,b,c), fee, dot, list(map(float,errors)))
    for bits in (48,64,65,80):
        a, left = squeeze(front,bits)
        b, right = squeeze(rear,bits)
        c, prices_up = squeeze(dual,bits)
        fee, dot, values = dots(left,right,prices_up)
        errors = []
        for x, target in zip(values,expected):
            num = x << (a+b+c)
            assert target <= num <= target*(1+Fraction(1,2**(bits-1)))**3
            errors.append(float(Fraction(num-target,target)))
        print("bottom",bits, (a,b,c), fee, dot, errors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    table = moments.differences(moments.numerators(moments.ROOT,28),28)
    base = [[table.get((c,j),0) for j in range(29)] for c in range(6)]
    check(*inputs(),prices(base))

"""Independent terminal and route tables used in the last eight dates."""
from collections import Counter
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeGuard as guard


def paths(height):
    end = 2**height
    options = [[] for _ in range(end)]
    for level in range(height):
        step = 2**level
        for x in range(0,end+1,2*step):
            left,right = max(0,x-step),min(end,x+step)
            for i in range(left,right):
                options[i].append((left,right,height-1-level))

    @cache
    def suffix(prev,site):
        ans = Counter()
        for left,right,g in options[site]:
            if left <= prev:
                continue
            if right == end:
                ans[1,g] += 1
            else:
                for (d,last),m in suffix(site,right).items():
                    if d < 45:
                        ans[d+1,last] += m
        return ans

    out = suffix(-1,0)
    suffix.cache_clear()
    return out


def direct_rows():
    # First expand the two binomials at each mask size. Invert the
    # signed differences only after summing over all target words.
    rows = {}
    blocks = guard.bank()
    for k in range(9):
        for t in range(9-k):
            by_mask = [[0]*5 for _ in range(k+t+1)]
            for (m,a,b,c,d),count in blocks.items():
                u = [comb(k,i)*a**(k-i)*b**i for i in range(k+1)]
                v = [comb(t,i)*c**(t-i)*d**i for i in range(t+1)]
                for i,x in enumerate(u):
                    for h,y in enumerate(v):
                        by_mask[i+h][m] += count*x*y
            row = {}
            for i,f in enumerate(by_mask):
                for l in range(5):
                    x = sum((-1)**(m-l)*comb(m,l)*f[m] for m in range(l,5))
                    assert x >= 0
                    if x:
                        row[i,l] = x*32400**(8-k-t)
            assert sum(row.values()) == 2025*32400**8*6**t
            rows[k,t] = row
    return rows


def terminal_check():
    direct = direct_rows()
    rho = [0,1,1,3,8,27,84] + [(4**i*280000)>>20 for i in range(7,47)]
    shape = [[1]+[0]*46]
    for l in range(4):
        nextrow = [0]*47
        for i,v in enumerate(shape[-1]):
            for j,w in enumerate(rho[:47-i]):
                nextrow[i+j] += v*w
        shape.append(nextrow)
    invoices = guard.invoices()

    @cache
    def charge(i,l,r):
        return sum(comb(i,u)*comb(r,v)*x*shape[l][r-v]*factorial(r-v)
                   for (u,v),x in invoices.items() if v <= r)

    table = guard.due40()
    for k in range(47):
        for b in range(47-k):
            total = 0
            for t in range(b+1):
                if k+t <= 8:
                    v = sum(x*charge(i,l,b-t) for (i,l),x in direct[k,t].items())
                else:
                    v = 2025*32400**8*6**t*max(charge(k+t,l,b-t) for l in range(5))
                total += comb(b,t)*v
            assert total == table[k][b]
    print('Matched 45 direct rows and 1128 terminal entries')


def check():
    for height in range(2,10):
        h = guard.deep.histogram(height,limit=45)
        assert paths(height) == {(d,g):m for d,v in h.items() for g,m in v.items()}
        if height <= 5:
            assert max(h) == 1 + 2**(height-1)
    print('Matched final generations through degree 45 at heights 2 to 9')
    terminal_check()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    check()

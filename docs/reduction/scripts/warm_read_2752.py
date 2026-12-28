"""Reproduce the selected hotRead and both coefficient arrays in ledger order."""
from math import factorial,perm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import warm_round_2752 as r
from warm_book_2752 import encode


def check(base):
    prices = r.prices(base)
    bills = []
    for b in range(16):
        rows = []
        d = r.rank.R*(16*r.rank.R)**b*4096**b
        for h in range(b+1):
            w = sum(f*y**(b-h)*z**h for (_,y,z),f in r.rank.hist()[15].items())
            fields = [encode((w>>(560*i))%r.rank.X,d) for i in range(b+1)]
            rows.append([(x%(1<<25))<<(x>>25) for x in fields])
        bills.append(([sum(sum(row[c:c+1] if c<6 else row[c:]) for row in rows)
                      for c in range(7)],[max(col) for col in zip(*rows)]))
    hot = {}
    for c,t in enumerate(base+[[r.moments.DEN]+[0]*28]):
        word = sum(x<<(4096*(28-y)) for y,x in enumerate(t))
        for p in range(16):
            n = 24-p-c
            assert sum(t)*2056**n < 1<<4096
            terms = t
            for _ in range(n):
                terms = [2048*x+8*y for x,y in zip(terms,terms[1:])]
            w = word*(2048+(8<<4096))**n
            for y in range(5+p):
                x = (w>>(4096*(28-y)))%(1<<4096)
                assert terms[y] == x
                hot[p,y,c] = x<<(11*(c+4+p))
    assert len(hot)==1400
    for p in range(16):
        scale = factorial(p)*2048**(24-p)
        for y in range(5+p):
            l = d = 0
            for b,(panel,right) in enumerate(bills):
                u = r.payout(15,2,b)
                l += perm(13,4)*r.payout(15,3,p)*u*sum(v*hot[p,y,c] for c,v in enumerate(panel))
                if b+p<=15:
                    d += u*perm(13,4)*r.payout(15-b,3,p)*sum(v*hot[p,y,min(6,i)] for i,v in enumerate(right))
            assert [scale*l,scale*d] == [row[p][y] for row in prices]
    print("hot digits",len(hot),"coefficient digits",400)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    t = r.moments.differences(r.moments.numerators(r.moments.ROOT,28),28)
    check([[t.get((c,i),0) for i in range(29)] for c in range(6)])

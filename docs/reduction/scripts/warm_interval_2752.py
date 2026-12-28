"""Check the restored lane results against both direct interval endpoints."""
from math import comb, perm
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import warm_round_2752 as price


def endpoint(a,b,g,delta):
    def scale(x,d):
        return max(0,x-delta)<<d
    values = [0,0]
    count = 0
    for p in range(16):
        for n in range(p+1):
            for h in range(n+1):
                for r in range(h+1):
                    e = 4+p-n+r
                    big = max(e,n)>12
                    x = scale(a[big][n][h],1073)*comb(h,r)*perm(e-4,r)
                    for i in range(e+1):
                        y = x*scale(b[big][e][i],1105)
                        for j in range(2):
                            values[j] += y*scale(g[j][p][i+h-r],4077)
                        count += 1
    assert count == 42636
    return values


def check(a,b,g):
    packed = [price.squeeze(block,170,True) for block in (a,b,g)]
    assert [d for d,_ in packed] == [1073,1105,4077]
    blocks = [rows for _,rows in packed]
    lower = endpoint(*blocks,1)
    upper = endpoint(*blocks,0)
    exact = price.dots(a,b,g)[2]
    src = Path(__file__).resolve().parents[3]/"src/WarmSource2752.lean"
    for name,l,x,u,k in zip(("late","debt"),lower,exact,upper,(125,150)):
        literal, = re.findall(rf"theorem {name} : .*? =\s+(0x[0-9a-f]+)",src.read_text())
        assert int(literal,16)<<6255 == u
        assert 0 < l <= x <= u and (u-l)*10**17 < k*l
        print(name,"relative gap",(u-l)/l)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    t = price.moments.differences(price.moments.numerators(price.moments.ROOT,28),28)
    check(*price.inputs(),price.prices([[t.get((c,i),0) for i in range(29)] for c in range(6)]))

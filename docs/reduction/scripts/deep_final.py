"""Forward coefficient check of the joint finish positions at loads 29 to 45."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, comb, factorial
from pathlib import Path
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLarge as large

guard = large.guard
deep = large.deep
Q = 2048


@cache
def choose(n,a,h,z):
    assert h + z <= a <= n
    p = [1]
    for m,b in [(n-a,1),(a-h-z,2),(z,4),(h,8)]:
        t = [0]*(len(p)+m)
        for i in range(m+1):
            w = comb(m,i)*b**i
            for k,v in enumerate(p):
                t[k+i] += w*v
        p = t
    assert len(p) == n+1
    return tuple(p)


def make(stop):
    due = guard.due40() if stop == 40 else guard.due44()
    extra = int(stop == 44)

    @cache
    def value(old,recent,i,b):
        if old:
            return ((Q+extra)*value(old-1,recent,i,b)
                    + value(old-1,recent,i+1,b) + value(old-1,recent,i,b+1))
        if recent:
            return ((Q+4*extra)*value(0,recent-1,i,b)
                    + 4*value(0,recent-1,i+1,b) + 16*value(0,recent-1,i,b+1))
        return due[i][b]

    @cache
    def centered(j,n,a,c,i):
        if not c:
            return value(n-a,a,i,0)
        join = Q // 2**(stop-j-1)
        keep = Q if extra else Q-join
        return (keep*centered(j,n-1,a-1,c-1,i)
                + join*centered(j,n-1,a-1,c-1,i+1))
    return centered


@cache
def hist(j):
    return deep.histogram(45-j)


def row(price,n,j,w,data,loss):
    stop = 40 if j < 40 else 44
    den = 1020**5
    if stop == 40:
        den *= 2025*(16*2025)**8
    agg = [[0]*(n+1) for _ in range(3)]
    for c,a,h,z,v in [*data, (None,n,3,1,2*loss)]:
        if not v:
            continue
        p = [max(price(j,n,a,k,i) for k in range(n+1)) if c is None
             else price(j,n,a,c,i) for i in range(2)]
        for d,x in enumerate(choose(n,a,h,z)):
            if d < 3:
                continue
            t = v*x
            agg[2][d] += t
            if d <= (10 if stop == 40 else 17):
                agg[0][d] += t*p[0]
                agg[1][d] += t*p[1]
    cost = Counter()
    scale = 1 << (stop-1-j)
    for d,groups in hist(j).items():
        if d < 3 or d > n or (stop == 40 and d > 10):
            continue
        for g,m in groups.items():
            keep = scale
            if j == 39:
                keep = 0
            elif j < 39 and g == 0:
                keep -= 1
            term = (keep*agg[0][d] + (agg[1][d]<<g))*m*factorial(d)
            cost[min(11,d)] += F(term*(1+(d>=11)),scale*Q**(n+d)*den)
    if j < 40:
        b = deep.counts(45-j)
        extra = sum(F(2*agg[2][d]*factorial(d)*b.get(d,0),Q**d) for d in range(11,n+1))
        cost[11] = extra*min(1,F(2*n,2**(45-j)))
    return [ceil(w*cost[d]/2**256) for d in range(3,12)]


def main():
    keys = [(k,n,j) for n in range(29,46) for k in range(3) for j in range(36,44)]
    weights = large.early.weights()
    ws = {(True,k,n):weights[16<<k,n] for k,n,j in keys}
    requests = [guard.spec_for(key,ws) for key in keys]
    prices = [make(40),make(44)]
    a,b = sha256(),sha256()
    total = zeros = extra = 0
    with tempfile.TemporaryDirectory() as work:
        program = Path(work)/'prefix'
        large.fold.compile_program(program)
        rows = large.fold.generate(program,requests,centers=True)
        for key,spec,raw in zip(keys,requests,rows,strict=True):
            k,n,j = key
            a.update(raw.encode())
            data,loss = guard.decode(spec,raw)
            cells = row(prices[j>=40],n,j,ws[True,k,n],data,loss)
            b.update((' '.join(map(str,(*key,*cells)))+'\n').encode())
            total += sum(cells)
            zeros += cells.count(0)
            if j < 40:
                extra += cells[-1]
            if j==43 and k==2:
                print(n,total,flush=True)
    print(a.hexdigest(),b.hexdigest(),total,zeros,extra)
    assert a.hexdigest() == '99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a'
    assert b.hexdigest() == 'f7eae39c6c3c10473ff8d3d6f143600ae3a8ea93353756c679bf6b27c37b9a06'
    assert (total,zeros,extra) == (114961936,816,205)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()

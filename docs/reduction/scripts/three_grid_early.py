"""Retained empty-mask contributions outside the final handoff cell."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from math import comb, factorial, perm
import importlib.util
import math
import tempfile

spec = importlib.util.spec_from_file_location("hand",Path(__file__).with_name("three_grid_handoff.py"))
H = importlib.util.module_from_spec(spec)
spec.loader.exec_module(H)
B,D,M,rows = H.B,H.D,H.M,H.rows
N = 15
S = 1<<320
MOD = 2049


def divide(x,y):
    return (x+y-1 if H.UPPER else x)//y


def rounded(x):
    return math.ceil(x) if H.UPPER else math.floor(x)


@cache
def step(b,k,a,stop=None):
    if stop:
        return tuple(rounded(x*S) for x in stop.runs(k,a))
    return tuple(rounded(x*S) for x in D.direct("last" if b==32 else H.M.U.wordname(b),k,a))


def direct_tables(stop=None):
    # No marks. Select the empty-mask calculation or the immediate stopping supply.
    if stop:
        assert H.UPPER
    table = {(36,k,0,h,0,0):rounded(S*(stop.terminal(k,h) if stop else D.terminal(k,2,h)))
             for k in range(N+1) for h in range(N+1-k)}
    for b in range(32,3,-4):
        shifts = Counter()
        for (t,k,a,u,c,d),z in table.items():
            if t!=b+4 or not z:
                continue
            for j in range(u+1):
                for y in range(c+1):
                    for v in range(d+1):
                        r = j+y+v
                        shifts[k,r,a,u-j,c+d-y-v] += divide(z*factorial(r)*comb(u,j)*comb(c,y)
                                                        *comb(d,v),3**v)
        by = defaultdict(list)
        for (i,r,x,y,z),p in shifts.items():
            if b>=28 and z:
                continue
            by[i].append((r,x+y if b==32 else x,0 if b==32 else y,z,p))
        for k in range(N+1):
            for a in range(N+1-k):
                out = Counter()
                for i,val in enumerate(step(b,k,a,stop)):
                    if val:
                        for r,x,y,z,p in by[i]:
                            if r<=k+a-i and k+a+x+y+z<=N:
                                out[x,y,z] += divide(val*comb(k+a-i,r)*p,S*(256 if b==32 else 512)**r)
                for (x,y,z),p in out.items():
                    table[b,k,a,x,y,z] = p
    if stop:
        return table
    for k in (1,2):
        for n in range(5):
            s = sum(table.get((28,k,x,y,n-x-y,0),0)
                    for x in range(n+1) for y in range(n-x+1))
            assert 0 <= (-1 if H.UPPER else 1)*(H.colors(n,k)-Q(s*factorial(n),S)) < Q(1,1<<240)
    return table

@cache
def score(b,w):
    def rate(t):
        n = w<<t
        return Q(max(0,n//MOD-(H.cap(1<<t) if t>=10 else 0)),n)
    scores = Counter()
    for y in range(0,256,2):
        x = 2*rate(b)
        for h in range(1,8):
            c = 1-2*((y>>h)&1)
            x += sum(rate(b-h)*H.extension(h,y,c*z)/(1<<h) for z in (1025,1026))
            x += rate(b-h-1)*H.extension(h,y,c*2)/(2<<h)
        scores[x] += 1
    return scores


@cache
def moments(b,w,a):
    if H.UPPER:
        return Q(H.cap(w<<b)-(1<<b)//MOD,w<<b)**a
    return sum(n*x**a for x,n in score(b,w).items())/128


@cache
def exits(l,b):
    cur = {(l,0):Q(1)}
    for d in range(0,b,4):
        out = Counter()
        matrix = H.matrix(24 if d==b-4 else d)
        for (k,h),p in cur.items():
            for i,r,x in matrix[k,0]:
                if i or d==b-4:
                    out[i,h+r] += p*x/H.S
        cur = out
    return cur


@cache
def color(b,k,m,a,restrict):
    # m active roles or late departures, a active unused cold labels.
    n = m+a
    total = Q(0)
    for d in range(n+1):
        for x in range(n-d+1):
            prob = sum(Q(comb(m,u)*comb(a,d-u)*comb(a-d+u if restrict else n-d,x),
                         3**u*comb(n,d)*comb(n-d,x))
                       for u in range(max(0,d-a),min(d,m)+1))
            total += prob*sum(T.get((b,k,x,y,n-d-x-y,d),0) for y in range(n-d-x+1))
    return total*factorial(n)/S


@cache
def with_roles(b,k,h,a,restrict):
    return sum(x*color(b,k,h+m,a,restrict) for m,x in H.marks().items())


def amount(i,b,index,restrict):
    q,w = i+4,16<<index
    n = w<<b
    scale = rows.weight(i,index)*rows.unit_cap(index)*perm(q,3)*Q(H.cap(n) if H.UPPER else n//MOD,n)**3
    total = Q(0)
    for l in range(1,i+2):
        u = i+1-l
        v = Q(comb(i+1,l),w**l)
        for a in range(u+1):
            base = v*comb(u,a)*(Q(w-1,w) if H.UPPER else Q(925,1000))**(u-a)*moments(b,w,a)
            total += base*sum(p*with_roles(b,k+1,h,a,restrict) for (k,h),p in exits(l,b).items())
    return scale*total


def representative():
    # Target and target owner zero, j=15, w=16, shape 2, q=6.
    first = 1025+8*MOD
    second = 1024+32*MOD
    assert first>>14==second>>16==1
    assert (2*first)%MOD==1
    assert (2*first+1)%MOD==2 and (4*first+2)%MOD==4
    assert H.extension(1,0,2) and second%MOD==1024
    assert tuple(x//2 for x in (1028,1027,1026))==(514,513,513)
    for d in (514,513,2,4,1024):
        assert d not in (0,1,1025,1026)
        assert 2*d%MOD not in (1,3)
    # Turn zero at 15 for both helpers with small positive differences.
    assert (2+1)%MOD!=1 and (4+1)%MOD!=1
    # One return from the first word into the next B slot.
    value = D.direct("middle",1,1)[1]*Q(T[20,1,1,1,0,0],S*512)
    assert value>0
    print("representative continuation",float(value))


if __name__=="__main__":
    H.geometry()
    with tempfile.TemporaryDirectory() as tmp:
        M.compile_words(str(Path(tmp)/"words"))
        with M.processor(str(Path(tmp)/"words")) as H.worker:
            for upper,restrict in ((False,False),(False,True),(True,False),(True,True)):
                if upper!=H.UPPER or "T" not in globals():
                    H.UPPER = upper
                    for fn in (step,exits,moments,color,with_roles,H.matrix):
                        fn.cache_clear()
                    T = direct_tables()
                    representative()
                total = net = Q(0)
                for i in range(11):
                    prices = {(b,k):amount(i,b,k,restrict) for b in range(12,25,4) for k in range(3)}
                    for b,k in prices:
                        assert B.shapes.fraction_s(i+4,b-1,(0,None))==1
                        assert all(B.shapes.eligible_s(i+4,b-1,s,k,(0,None)) for s in range(3))
                    excess = sum(max(0,p-rows.triple_cell(i,b-1,k)) for (b,k),p in prices.items())
                    budget = Q(rows.RESERVE[i],2**32)+sum(rows.debit(i,k) for k in range(3))
                    residual = max(0,excess-budget)
                    print(i,*(f"{float(x):.10g}" for x in
                              (*[sum(prices[b,k] for k in range(3)) for b in range(12,25,4)],
                               excess,residual)),flush=True)
                    total += excess
                    net += residual
                print(upper,restrict,float(total),float(net))

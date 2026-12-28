"""Policy-independent bound by minimizing the forced records after contraction."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb,factorial,perm,floor
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("pilot",Path(__file__).with_name("three_grid_pilot.py"))
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
P,H,X = U.P,U.H,U.X


def roles(s):
    g = P.shapes.near(s)
    out = Counter({0:Q(1<<g)})
    for x in (Q(6 if s else 0,1024),Q(6,1024),Q(2<<g,512)):
        for n,v in list(out.items()):
            out[n+1] += x*v
    return out


def opening(head):
    W = Counter()
    for (k,g,n),v in head.items():
        for a in range(n+1):
            p = v*Q(comb(n,a)*factorial(n+g),comb(n+g,a))
            for y in range(n+g-a+1):
                W[k,a,y,n+g-a-y] += p
    return W


@cache
def rows(b):
    T = defaultdict(Counter)
    for k in range(16):
        for a in range(16-k):
            for mask,rank in enumerate(X.ranks("middle" if b==28 else "last",k,a)):
                d = mask.bit_count()
                if k+a+d<=15:
                    for i,x in enumerate(rank):
                        if x:
                            T[i][k,a,d] += x
    scale = X.denominator(x for row in T.values() for x in row.values())
    return scale,{i:[(k,a,d,x.numerator*(scale//x.denominator))
                     for (k,a,d),x in row.items()] for i,row in T.items()}


@cache
def factors(b,C,dep,m):
    # Scale by 512^15. Direct grade zero reuses cost at least 1/512.
    return [perm(C,j)*sum(comb(m,r)*comb(dep,j-r)*(2 if b==32 else 1)**(j-r)
                          for r in range(min(m,j)+1)) << (9*(15-j))
            for j in range(min(C,dep+m)+1)]


def push(W,b):
    den = X.denominator(W.values())
    V = Counter({z:x.numerator*(den//x.denominator) for z,x in W.items()})
    scale,R = rows(b)
    out = Counter()
    for i,row in R.items():
        for B in range(16-i if b==28 else 1):
            for C in range(16-i-B):
                for k,a,d,x in row:
                    def pay(m):
                        return sum(p*V[k,a+m,B if b==28 else C-j,C-j if b==28 else 0]
                                   for j,p in enumerate(factors(b,C,k+a-i,m)))
                    out[i,B,C,0] += x*min(pay(m) for m in range(d+1))
    common = den*scale*(512**15)
    return Counter({z:Q(x,common) for z,x in out.items() if x})


def forced(W):
    for b in (28,32):
        W = push(W,b)
    return sum(v*X.S.terminal(i,h) for (i,_,h,_),v in W.items())


if __name__=="__main__":
    U.checks(96)
    assert sum((roles(s) for s in range(3)),Counter())==H.marks()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"w")
        P.M.compile_words(exe)
        with P.M.processor(exe) as H.worker:
            base = U.prefix(96,{0:Q(1)})
    total = Q(0)
    for s in range(3):
        head = Counter()
        for (k,h,a),p in base.items():
            for n,x in roles(s).items():
                head[k,h+n,a] += p*x
        v = forced(opening(head))
        print(s,floor(v*2**32),float(v),flush=True)
        total += v
    print("total",floor(total*2**32),float(total),"booking",P.rows.read_interior(P.rows.WORD[10],27,0))

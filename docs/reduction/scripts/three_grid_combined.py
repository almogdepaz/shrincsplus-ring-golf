"""Positive grid terms with two departing ordinary labels. No lookup tables."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("idle", Path(__file__).with_name("three_grid_idle.py"))
I = importlib.util.module_from_spec(spec)
spec.loader.exec_module(I)
D,B,rows = I.D,I.B,I.rows


def geometry():
    for s in range(3):
        D.validate(27,s)
    for delta in [64]+[sign*(1<<(27-d)) for d in range(18,27) for sign in (-1,1)]:
        assert delta%2049 not in (0,1,1025,1026)
    assert (1<<(28-18))<2049


@cache
def rank(d):
    p = Q(1)
    for f in range(0,28,4):
        name = "top" if f==0 else "second" if f==4 else "middle"
        req = [(r,[0,1] if f+r<d else [0]) for r in range(4) if f+r!=d and f+r<26]
        p *= B.fixed_block(name,2,req)
    return p


@cache
def head(gone):
    # Unordered choice of two active labels. Assign the earlier departure.
    def rate(d):
        return Q(1<<(27-d),512) if gone else 1
    return sum((1 if d==26 else 2)*rank(d)*rate(d)*rate(26) for d in range(18,27))


@cache
def entry(A,H,C,returns):
    # H denotes the B count. C is still pending at 32, fresh at 36.
    total = Q(0)
    for i,x in enumerate(D.direct("middle",1,A)):
        for k,y in enumerate(D.direct("last",i,H)):
            for r in range(2+A-i if returns else 1):
                for s in range(i+H-k+1 if returns else 1):
                    ways = math.comb(1+A-i,r)*math.comb(i+H-k,s)*math.perm(C+r+s,r+s)
                    total += x*y*Q(ways,512**r*256**s)*D.terminal(k,2,C+r+s)
    if C==0:
        if returns:
            assert total==I.delayed(28,1,A,H)
        else:
            assert total<=I.delayed(28,1,A,H)
    if not returns:
        assert total==sum(x*y*D.terminal(k,2,C)
                          for i,x in enumerate(D.direct("middle",1,A))
                          for k,y in enumerate(D.direct("last",i,H)))
    return total


@cache
def colors(n,returns,quiet_only):
    return math.factorial(n)*sum(
        entry(a,h,n-a-h,returns)*(Q(math.comb(n-3,a),math.comb(n,a)) if quiet_only else 1)
        for a in range(n+1) for h in range(n-a+1))


def term(i,k,limit,returns,quiet_only=False,gone=False):
    q = i+4
    N = 16<<(k+28)
    assert all(B.shapes.eligible_s(q,27,s,k,(0,None)) for s in range(3))
    assert B.shapes.fraction_s(q,27,(0,None))==1
    idle = Q(I.remove_starts(N),N)
    fresh = Q(N//2049-1,N)
    scale = rows.weight(i,k)*rows.unit_cap(k)*math.perm(q,3)*math.comb(q-3,2)*10*N
    p = scale*head(gone)*Q(1,N)**3*Q(N//2049,N)**3
    return p*sum(math.comb(i-1,a)*idle**(i-1-a)*fresh**a*colors(3+a,returns,quiet_only)
                 for a in range(min(i-1,limit)+1))


if __name__=="__main__":
    geometry()
    rows.self_check()
    total = [Q(0)]*4
    for i in range(1,25):
        line = [term(i,0,1,False)]
        for quiet,gone in [(False,False),(True,False),(False,True)]:
            line.append(sum(term(i,k,3,True,quiet,gone) for k in range(3)))
        print(i,*(f"{float(x):.9g}" for x in line))
        total = [a+b for a,b in zip(total,line)]
    assert total[0]>3700 and total[1]>10320 and total[2]>2235
    print("sum",*(f"{float(x):.12g}" for x in total))

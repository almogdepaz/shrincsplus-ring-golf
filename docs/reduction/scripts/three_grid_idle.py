"""Idle ordinary labels in three last-slot cells, using rational replay terms."""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("margin", Path(__file__).with_name("three_grid_margin.py"))
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)
B,D,rows = M.B,M.D,M.rows


def rank_ratio():
    old = B.fixed_block("middle",1,[(r,[0]) for r in range(3)],[(3,[0])])
    new = B.fixed_block("middle",1,[(r,[0]) for r in range(2)])
    return new/old


def remove_starts(count):
    # Reserve all four exceptional residues in any consecutive interval.
    return count - 4*math.ceil(Q(count,B.MOD))


def terms(j,k):
    t,w = j+1,16<<k
    first = M.witness(0,j,k)
    L = first/M.early(t,2,1)
    # Recover the baseline from section 8 without a target bit restriction.
    _,_,simple = M.S.price(0,j,k)
    def mass(g):
        return Q((w<<(t+g))//B.MOD,w<<(t+g))
    def rest(g):
        return mass(g)-Q(math.ceil(Q(1<<(t+g-8),B.MOD)),w<<(t+g))
    old = (w<<(t+2))*Q(1,2)*Q((w<<t)//B.MOD,w<<(t+1))**2
    base = simple/old*sum((w<<(t+1+g))*rest(f)*rest(1)*rest(0)/mass(0)
                         for f,g in ((0,1),(1,0),(1,1)))
    assert 0<base<L
    allowed = Q(remove_starts(w<<t),w<<t)
    other = allowed-Q(1,w<<8)
    gain = sum(D.gain(d)*Q(remove_starts(1<<(t-d-1)),w<<t) for d in range(8,t-4))
    assert allowed>other>0 and gain>0
    return L,base,allowed,other,gain


def delayed(t,K,A,n):
    # n labels in B. At the first boundary retain only the term shifting
    # all of B into the next A. Earlier cuts use no returns before 28.
    if t<28:
        return sum(x*M.early(t+4,i,n) for i,x in enumerate(D.direct("middle",K,A)))
    total = 0
    for i,x in enumerate(D.direct("middle",K,A)):
        for k,y in enumerate(D.direct("last",i,n)):
            for r in range(K+A-i+1):
                for s in range(i+n-k+1):
                    ways = math.comb(K+A-i,r)*math.comb(i+n-k,s)*math.factorial(r+s)
                    total += x*y*Q(ways,512**r*256**s)*D.terminal(k,2,r+s)
    return total


def run():
    rows.self_check()
    bad = {0,1,1025,1026}
    assert bad=={x for x in range(B.MOD) if x in (0,1) or
                 {2,3} & {(2*x+a)%B.MOD for a in range(2)}}
    ratio = rank_ratio()
    total = [[Q(0)]*25 for _ in range(3)]
    for j in (19,23,27):
        t = j+1
        direct = M.early(t,2,1)+2*ratio*M.early(t,1,2)
        hot = delayed(t,2,0,1)
        both = hot+2*ratio*delayed(t,1,0,2)
        near = both+ratio*delayed(t,1,1,1)
        for k in range(3):
            L,base,allowed,other,gain = terms(j,k)
            for i in range(25):
                assert all(B.shapes.eligible_s(i+4,j,s,k,(0,None)) for s in range(3))
                assert B.shapes.fraction_s(i+4,j,(0,None))==1
                price = L*allowed**i
                if i:
                    price += base*gain*i*other**(i-1)
                price *= math.comb(i+4,4)*rows.weight(i,k)/rows.weight(0,k)
                for col,charge in zip(total,(direct,near,both)):
                    col[i] += max(0,price*charge-rows.triple_cell(i,j,k))
    for i,(excess,near,both) in enumerate(zip(*total)):
        cap = Q(rows.RESERVE[i],2**32)+sum(rows.debit(i,k) for k in range(3))
        assert (excess>cap)==(i<=9)
        print(i,*(f"{float(x):.8g}" for x in (cap,excess,near,both)))


if __name__=="__main__":
    run()

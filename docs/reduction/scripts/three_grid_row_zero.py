"""Row-zero counterexample at the unrestricted replay, all arithmetic rational."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("direct", Path(__file__).with_name("three_grid_direct.py"))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
B = D.B


def rank():
    # Explicit pairs, without using signed masks in the final prefix word.
    words = B.words("middle")
    old = new = 0
    for x,c in words.items():
        for y,d in words.items():
            if y[0]>=x[0] and y[1]>=x[1]:
                new += c*d
                if y[2]>=x[2] and y[3]<x[3]:
                    old += c*d
    den = sum(words.values())**2
    assert Q(old,den) == B.fixed_block("middle",1,[(r,[0]) for r in range(3)],[(3,[0])])
    assert Q(new,den) == B.fixed_block("middle",1,[(r,[0]) for r in range(2)])
    return Q(new,old)


def check_turns():
    # In the bit-j-zero frame the target before 26 is translated to 0.
    for bit in (0,1):
        parent = 1-bit
        sibling = 2*bit + 1
        helper = 2*parent
        assert sibling not in {helper,helper+1}
        assert abs(helper-2*bit)==2
        assert {2*helper,2*helper+1}.isdisjoint({2*sibling,2*sibling+1})


@cache
def plain(name,K,A):
    # Expand a degree-at-most-three polynomial by multiplication, no packing.
    r,atoms = D.factors(name)
    out = [0]*(K+A+1)
    for (c,d,a,b),mult in atoms.items():
        v = [mult]
        for x,y in [(c,d)]*K+[(a,b)]*A:
            v = [x*h+y*l for h,l in zip(v+[0],[0]+v)]
        for i,x in enumerate(v):
            out[i] += x
    result = [Q(x,r*(16*r)**(K+A)*math.factorial(A)) for x in out]
    assert result == D.direct(name,K,A)
    return result


@cache
def tail(i,h,b):
    if b==44:
        return D.guard(i,h)
    return sum(p*tail(k,h-a,b+4) for a in range(h+1)
               for k,p in enumerate(plain("last",i,a)))


def continuation(K,A):
    # Enumerate the two departure cohorts before evaluating the terminal.
    assert K+A==3
    total = Q(0)
    for i,x in enumerate(plain("middle",K,A)):
        for k,y in enumerate(plain("last",i,0)):
            for r in range(3-i+1):
                for s in range(i-k+1):
                    ways = math.comb(3-i,r)*math.comb(i-k,s)*math.factorial(r+s)
                    total += x*y*Q(ways,512**r*256**s)*tail(k,r+s,36)
    assert total==D.bill(K,A,4)
    return total


if __name__=="__main__":
    check_turns()
    ratio = rank()
    budget = B.rows.row(0)[1]
    subtotal = Q(0)
    for k in range(3):
        K,A,L = D.boosted(0,27,k)
        assert (K,A)==(2,1)
        old = L*continuation(2,1)
        new = 2*ratio*L*continuation(1,2)
        booking = B.rows.triple_cell(0,27,k)
        if k==0:
            assert new>booking+budget
            print("threshold",float((booking+budget)/(2*ratio*L)))
        excess = max(0,new+old-booking)
        subtotal += excess
        print(k,*(f"{float(x):.12g}" for x in (booking,old,new,excess)))
    print("row",*(f"{float(x):.12g}" for x in (subtotal,budget,subtotal-budget)))

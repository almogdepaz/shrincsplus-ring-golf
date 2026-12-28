"""A conservative supply table from the immediate stopping policy."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import importlib.util

spec = importlib.util.spec_from_file_location("direct",Path(__file__).with_name("three_grid_direct.py"))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
N = 15


@cache
def masks(k,a):
    # Sum the survivor polynomials over masks of each cardinality.
    result = []
    for h in range(5):
        r,atoms = D.factors("last",h)
        den = r*(16*r)**(k+a)
        lane = 1<<640
        assert 16*den*6**a < lane
        z = sum(mult*(c+d*lane)**k*(x+y*lane)**a
                for (c,d,x,y),mult in atoms.items())
        vals = []
        for _ in range(k+a+1):
            z,v = divmod(z,lane)
            vals.append(Q(v,den))
        assert not z
        result.append(vals)
    assert sum(result[0])==6**a
    for i,x in enumerate(D.direct("last",k,a)):
        assert sum((-1)**h*result[h][i] for h in range(5))==x*factorial(a)
    return result


@cache
def end_count(n):
    if n<=6:
        return [0,1,1,3,8,27,84][n]
    return 4**n*280000//1048576


@cache
def poly(n,d):
    if d==0:
        return int(n==0)
    return sum(end_count(i)*poly(n-i,d-1) for i in range(1,n+1))


@cache
def delta(n,d):
    return factorial(n)*sum((-1)**(d-i)*comb(d,i)*poly(n,i) for i in range(d+1))


@cache
def guard(d,i,l):
    # D.guard sums over the centered guard choices and divides by b!.
    return sum(comb(l,b)*delta(l-b,d)*factorial(b)*D.guard(i,b)
               for b in range(min(4,l)+1))


@cache
def quote(k,h,first=0):
    return sum(comb(h,j)*x*guard(first+d,i,h-j)
               for j in range(h+1) for d,row in enumerate(masks(k,j))
               for i,x in enumerate(row) if x)


@cache
def terminal(k,h):
    price = sum(comb(h,j)*x*quote(i,h-j,d)
                for j in range(h+1) for d,row in enumerate(masks(k,j))
                for i,x in enumerate(row) if x)
    return max(Q(0),price)/factorial(h)


@cache
def runs(k,a):
    return [Q(sum(comb(k,j)*15**(k-j)*comb(a,i-j)*81**(a-i+j)*15**(i-j)
                  for j in range(max(0,i-a),min(k,i)+1)),16**(k+a))
            for i in range(k+a+1)]


if __name__=="__main__":
    for n in range(N+1):
        for k in range(n+1):
            h = n-k
            assert sum(runs(k,h))==6**h
            t = terminal(k,h)
            assert t>=D.terminal(k,2,h)
            if n<=3:
                print(k,h,float(t))

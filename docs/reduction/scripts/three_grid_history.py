"""One exact alignment history, other terminal helpers relaxed."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("suffix",Path(__file__).with_name("three_grid_suffix.py"))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
B, P = S.B, S.P
M = B.MOD


def pairs(r, delta):
    # Number of i,j < r such that r*delta + i-j = 0 mod M.
    full, tail = divmod(r,M)
    shift = (r*delta) % M
    return M*full**2 + 2*full*tail + max(0,tail-shift) + max(0,tail+shift-M)


@cache
def history(release, start, width):
    # At release the signed difference is start-i, with i uniform below width.
    # At t count equality followed by all matching turns through site 44.
    cdf = []
    for t in range(36,45):
        r = 1 << (t-release)
        total = sum(pairs(r,start-i) for i in range(width))
        cdf.append(Q(total,width*r*r*(1 << (44-t))))
    assert all(a <= b for a,b in zip(cdf,cdf[1:]))
    return tuple(cdf)


def marker(j,g,x,near=False):
    width = 1 << g
    scale = 2 if near else 1
    return history(j+1+g+int(near),scale*(1024+x-width),scale*width)


@cache
def mean_history(n,j,s,q):
    # n original labels plus the inserted helper.
    g = B.shapes.near(s)
    histories = [marker(j,int(s != 0),0),marker(j,1,1),
                 marker(j,g,1 << g,True),history(j+1+g,0,1 << g)]
    e,extra = q
    if extra is not None:
        histories.append(marker(j+e,*extra))
    # Site 24 of an unmarked label can be arbitrary. Zero maximizes every CDF.
    histories.extend([history(24,0,1)]*(n+1-len(histories)))
    assert len(histories) == n+1
    return tuple(sum(col)/(n+1) for col in zip(*histories))


@cache
def residual(n,L,m):
    w = S.missed(m)
    table = S.cover(n-m,L)
    values = []
    for t in range(36,45):
        missing = (1 << (t-36))-1
        values.append(Q(sum(u*v*table[(i+16*j)|missing]
                            for i,u in enumerate(w) for j,v in enumerate(w)),
                        S.SCALE*sum(w)**2))
    assert all(x>=y for x,y in zip(values,values[1:]))
    return values


@cache
def price(n,L,cdf):
    # n includes the inserted helper. Only the unique aligned label changes.
    zero,old,many = S.parts(n,L)
    pi = B.spread(44-L)
    assert cdf[-1] <= pi
    cost = residual(n,L,1)
    exact = sum((y-x)*v for x,y,v in zip((0,)+cdf,cdf,cost))
    one = S.guard(n,L)[1]*exact/pi
    assert 0 <= one <= old
    return zero+one+many


def results(n,j,k):
    shapes, rows = B.shapes, B.rows
    baseline, improved, floor = 0,0,0
    for s in range(3):
        base = [j+1+g for g in (int(s != 0),1,shapes.near(s))]
        for q in shapes.SHAPES:
            if not shapes.eligible_s(n,j,s,k,q):
                continue
            e,extra = q
            depths = base + ([] if extra is None else [j+e+1+extra[0]])
            L = max(depths+[base[2]+1])
            mass = shapes.mult(n,q)*shapes.fraction_s(n,j,q)*Q(1,512)**len(depths)
            other = B.terminal(n,L)
            zero,one,many = S.parts(n+1,L)
            baseline += mass*min(other,zero+one+many)
            improved += mass*min(other,price(n+1,L,mean_history(n,j,s,q)))
            floor += mass*min(other,zero+many)
    factor = P.stages(n,k)[-1][0]*rows.unit_cap(k)*rows.weight(n-4,k)*n*(n-1)*(n-2)
    factor /= rows.triple_cell(n-4,j,k)
    return [math.log2(x*factor) for x in (baseline,improved,floor)]


def check():
    for d in range(3,21):
        r = 1 << d
        for delta in (0,1,-1,1023,1024,1025,2048):
            ref = sum(r-abs(x-r*delta) for x in range(((r*delta-r)//M+1)*M,r*delta+r,M))
            assert ref == pairs(r,delta)
        assert all(pairs(r,i) <= pairs(r,0) for i in range(M))


if __name__ == "__main__":
    check()
    for n in B.LOADS:
        for j,k in B.CELLS:
            print(n-4,j,k,*(f"{x:.2f}" for x in results(n,j,k)),flush=True)

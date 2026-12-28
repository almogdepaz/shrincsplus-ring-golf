"""Upper bound for two adjacent ordinary blocks and the terminal guard."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("path",Path(__file__).with_name("three_grid_path.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
B = P.B
M = 2049
SCALE = 1 << 100


def trajectory(bits):
    # At edge e, a send into the specified ray fixes the helper site
    # and turn immediately before the edge. Group by earliest recorded edge.
    rays = {}
    y = 0
    for t in range(36,44):
        side = 1-((bits >> (t-36))&1)
        x = 2*y+side
        for e in range(t+1,47):
            rays[e,x] = 1 << (t-36)
            x = 2*x+side
        y = 2*y+1-side
    # A touching helper can only make ranked hits and then must be aligned.
    for (e,x), hit in rays.items():
        if e <= 44:
            span = 1 << (44-e)
            for direction in (-1,1):
                for z in range(span):
                    delta = (x+direction)*span+z-y
                    if (4*delta+3)%M <= 6:
                        assert delta == 0 and hit == 1 << (e-37)
                        assert (x+direction) == y//span
        else:
            span = 1 << (46-e)
            assert not all((x*span+z-4*y+3)%M <= 9 for z in range(span))
    counts = Counter()
    for (e,x), hit in rays.items():
        for a in range(2):
            start = (x+2*a-1)%M
            for z in range(1 << (46-e)):
                pos, mask = start, hit
                for d in range(e+1,47):
                    b = (z >> (46-d))&1
                    mask |= rays.get((d,B.step(pos,1-b)),0)
                    pos = B.step(pos,b)
                mask |= rays.get((46,pos),0)
                counts[e-1,mask] += 1
        if e == 46:
            counts[46,hit] += 1
    return counts


@cache
def maxima():
    # Upper envelope for one helper hitting every member of a subset.
    tables = {L:[0]*256 for L in range(26,34)}
    weights = {L:[int(SCALE*B.spread(d-L)) >> (46-d) for d in range(36,47)]
               for L in tables}
    for bits in range(256):
        hist = trajectory(bits)
        for L, table in tables.items():
            p = [0]*256
            for (d,mask), count in hist.items():
                p[mask] += weights[L][d-36]*count
            for i in range(8):
                b = 1 << i
                for mask in range(256):
                    if not mask & b:
                        p[mask] += p[mask|b]
            for mask,x in enumerate(p):
                table[mask] = max(table[mask],x)
    return tables


@cache
def cover(n,L):
    if not n:
        return [SCALE]+[0]*255
    prior = cover(n-1,L)
    hit = maxima()[L]
    ans = [SCALE]*256
    for mask in range(1,256):
        pivot = mask & -mask
        s = sum(hit[u|pivot]*prior[mask^u^pivot] for u in B.subsets(mask^pivot))
        ans[mask] = min(SCALE,(n*s+SCALE-1)//SCALE,
                        *(ans[mask ^ (1 << i)] for i in range(8) if mask & (1 << i)))
    return ans


@cache
def guard(n,L):
    # A dummy outcome of mass one covers no guard tests.
    den = B.spread(44-L).denominator
    assert B.spread(44-L) == Q(1,den)
    totals = [0]*(n+1)
    for (h,a), count in B.guard_polynomial().items():
        c = den*1020 + 6*1020 - (h-a)
        b = 1020-a
        for m in range(n+1):
            totals[m] += count * c**(n-m)*b**m
    assert min(totals)>=0
    return [Q(math.comb(n,m)*x,1020*(den*1020)**n) for m,x in enumerate(totals)]


@cache
def missed(m):
    # Distribution of dates missed by m aligned helpers with rank tests.
    w = B.words("last")
    raw = [0]*16
    for x,c in w.items():
        for s,h in enumerate(B.hits("last",x)):
            raw[s] += c*(2025-h)**m
    for b in (1,2,4,8):
        for s in range(16):
            if not s & b:
                raw[s] -= raw[s|b]
    assert min(raw)>=0 and sum(raw)==2025**(m+1)
    return raw


@cache
def parts(n,L):
    assert 26 <= L <= 33
    g = guard(n,L)
    values = [0]*3
    for m, mass in enumerate(g):
        w = missed(m)
        table = cover(n-m,L)
        prev = Q(0)
        for start in range(36,45):
            # Earliest alignment among m, conditional on the padded mass.
            cdf = min(1,m*B.spread(start-L)/((1 << (44-start))*B.spread(44-L))) if start<44 else 1
            missing = (1 << (start-36))-1
            if cdf>prev:
                values[min(m,2)] += mass*(cdf-prev)*Q(sum(u*v*table[(i+16*j)|missing]
                                              for i,u in enumerate(w) for j,v in enumerate(w)),
                                           SCALE*sum(w)**2)
            prev = cdf
    return values



def results(n,j,k):
    shapes, rows = B.shapes, B.rows
    old, new, best = 0,0,0
    contributions = [0]*3
    for s in range(3):
        base = [j+1+g for g in (int(s != 0),1,shapes.near(s))]
        for q in shapes.SHAPES:
            if not shapes.eligible_s(n,j,s,k,q):
                continue
            e,extra = q
            depths = base + ([] if extra is None else [j+e+1+extra[0]])
            L = max(depths+[base[2]+1])
            mass = shapes.mult(n,q)*shapes.fraction_s(n,j,q)*Q(1,512)**len(depths)
            group = parts(n+1,L)
            for i,v in enumerate(group):
                contributions[i] += mass*v
            prior = B.terminal(n,L)
            old += mass*prior
            new += mass*sum(group)
            best += mass*min(prior,sum(group))
    factor = P.stages(n,k)[-1][0]*rows.unit_cap(k)*rows.weight(n-4,k)*n*(n-1)*(n-2)
    factor /= rows.triple_cell(n-4,j,k)
    return [math.log2(x*factor) for x in (old,new,best)]+[100*float(x/new) for x in contributions]


if __name__ == "__main__":
    for n in B.LOADS:
        for j,k in B.CELLS:
            print(n-4,j,k,*(f"{x:.2f}" for x in results(n,j,k)),flush=True)

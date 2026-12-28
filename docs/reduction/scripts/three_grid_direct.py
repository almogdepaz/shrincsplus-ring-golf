"""Direct-only contribution of one census, exact without floating rank files."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math
import sys

spec = importlib.util.spec_from_file_location("witness", Path(__file__).with_name("three_grid_separator.py"))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
B = S.B


@cache
def factors(name,degree=None):
    w = B.words(name)
    r = sum(w.values())
    atoms = Counter()
    for x,count in w.items():
        hit = B.hits(name,x)
        for mask in range(16):
            if degree is not None and mask.bit_count()!=degree:
                continue
            def avoid(i,j):
                return r-hit[mask & ((1 << j)-(1 << i))]
            def live(i):
                depart = sum(avoid(i,j) << (3-j+i)
                             for j in range(i,4) if not mask & (1 << j))
                return depart,avoid(i,4) << i
            c,d = live(0)
            a,b = 0,0
            for slot in range(4):
                h,k = live(slot+1)
                a += 8*((0 if mask & (1 << slot) else r)+avoid(slot,slot+1))+h//2
                b += k//2
            if not mask:
                assert (c,d,a,b)==(15*r,r,81*r,15*r)
            atoms[c,d,a,b] += B.sign(mask)*count if degree is None else count
    return r, {k:v for k,v in atoms.items() if v}


@cache
def direct(name,K,A):
    r,atoms = factors(name)
    # For A=0 compress to two coordinates. Powers on integers pack
    # the survivor polynomial in disjoint lanes without carry.
    weights = Counter()
    for (c,d,a,b),mult in atoms.items():
        weights[c,d,a if A else 0,b if A else 0] += mult
    denom = r*(16*r)**(K+A)
    assert (16*denom*6**A).bit_length() < 640
    lane = 1 << 640
    z = sum(mult*(c+d*lane)**K*(a+b*lane)**A
            for (c,d,a,b),mult in weights.items() if mult)
    out = []
    for _ in range(K+A+1):
        z,x = divmod(z,lane)
        assert x <= denom*6**A
        out.append(Q(x,denom*math.factorial(A)))
    assert z==0
    assert sum(out)<=Q(6**A,math.factorial(A))
    if A==0 and K:
        assert out[-1]==S.word_pass(name,K)/16**K
    return out


@cache
def guard(i,h):
    # Only up to four named guard contributors are billed.
    result = Q(0)
    for u in range(min(i,4-h)+1):
        num = sum(c*(1020-a)**u*(6120-b+a)**h
                  for (b,a),c in B.guard_polynomial().items())
        assert num>=0
        result += Q(math.comb(i,u)*num,1020**(1+u+h)*math.factorial(h))
    return result


@cache
def terminal(i,blocks,h):
    if blocks==0:
        return guard(i,h)
    return sum(v*terminal(k,blocks-1,h-fresh)
               for fresh in range(h+1)
               for k,v in enumerate(direct("last",i,fresh)) if v)


@cache
def second(i,r,limit):
    # T32(i,0,r,0,0). Departed centers can return at the terminal.
    return sum(p * Q(math.comb(i-k,s)*math.perm(r+s,s),256**s)*terminal(k,2,r+s)
               for k,p in enumerate(direct("last",i,0)) if p
               for s in range(min(i-k,limit-r)+1))


@cache
def bill(K,A,limit):
    # T28(K,A,0,0,0), restricted to zero masks at each date.
    total = sum(p*Q(math.perm(K+A-i,r),512**r)*second(i,r,limit)
                for i,p in enumerate(direct("middle",K,A)) if p
                for r in range(min(K+A-i,limit)+1))
    assert total >= S.straight(K,A)
    return total


def first_views(j,s):
    # Average number of distinct inserted traces used in this census.
    lag = S.CUT-j-1
    g = B.shapes.near(s)
    if lag == 0:
        return Q(1)
    return Q(lag,2**g)


def validate(j,s):
    lag = S.CUT-j-1
    near = B.shapes.near(s)
    generations = (int(s!=0),1,near)
    covers = set()
    for v,g in enumerate(generations):
        mark = (2*(1<<g)-1-1024-(v if v<2 else 1<<g))%B.MOD
        for h in range(1<<g):
            delta = ((mark-h)*pow(2,-g,B.MOD))%B.MOD
            assert delta not in (0,1,2)
            covers.update({2,3} & {(2*delta+a)%B.MOD for a in range(2)})
            for path in range(1<<lag):
                if lag < g:
                    continue
                if path >> (lag-g) != h:
                    continue
                if v==2 and lag>g and not (path >> (lag-g-1))&1:
                    continue
                for target in range(1<<lag):
                    assert ((delta<<lag)+path-target)%B.MOD, (j,s,v,g,h,path,target)
    assert len(covers)<2
    # First departure dates give distinct traces by their first sibling visit.
    if lag:
        total = sum(1 if near and not x>>(lag-1) else lag-near for x in range(1<<lag))
        assert Q(total,1<<lag) == first_views(j,s)


@cache
def gain(d):
    result=Q(1)
    for i in range(d//4+1):
        name = ("top","second")[i] if i<2 else "middle"
        if i<d//4:
            p=S.word_pass(name,2)
        else:
            p=B.fixed_block(name,2,[(r,[0,1] if r<d%4 else [0]) for r in range(4) if r!=d%4])
        result*=p/S.word_pass(name,1)
    assert result>1
    return result-1


@cache
def departures(t,d,g,v):
    mark=(2*(1<<g)-1-1024-v)%B.MOD
    width=1<<(t+g-d)
    total=0
    for y in range(0,width,2<<g):
        start=width//2 if y<width//2 else 0
        first=start+(y+mark-start)%B.MOD
        total+=len(range(first,start+width//2,B.MOD))
    return Q(total,1<<(t-d-1))


def improved(t,w,g,v):
    # Restrict to early departures, safely before the last rank word.
    return sum(departures(t,d,g,v)*gain(d) for d in range(8,20))/(w<<(t+g))


def boosted(i,j,k):
    K,A,L = S.price(i,j,k)
    q,w,t = i+4,16<<k,j+1
    # Replace the old alpha, cost and two fixed idle cylinders.
    old_idle = Q((w<<t)//B.MOD,w<<max(S.CUT,t+1))
    old = (w<<(t+2))*Q(1,2 if t==S.CUT else 4)*old_idle**2
    new = 0
    for s in range(3):
        assert B.shapes.eligible_s(q,j,s,k,(0,None))
        validate(j,s)
        f = int(s!=0)
        far = Q((w<<(t+f))//B.MOD,w<<(t+f))
        mid = Q((w<<(t+1))//B.MOD,w<<(t+1))
        # When using middle exclude far matching the first 8 turns and root.
        skip = Q(math.ceil(Q(1<<(t+f-8),B.MOD)),w<<(t+f))
        assert far>skip
        idle = far*mid+improved(t,w,f,0)*mid+(far-skip)*improved(t,w,1,1)
        # For near average the bound over its preimages. Each has a
        # common cut key after fixing the remaining turns.
        ng = B.shapes.near(s)
        mskip = Q(math.ceil(Q(1<<(t+1-8),B.MOD)),w<<(t+1))
        assert mid>mskip
        near = Q((w<<t)//B.MOD,w<<t)
        idle += (far-skip)*(mid-mskip)*improved(t,w,ng,1<<ng)/near
        new += (w<<(t+1+B.shapes.near(s)))*first_views(j,s)*idle
    assert new>old
    return K,A,L*new/old


if __name__ == "__main__":
    for name in ("middle","last"):
        assert direct(name,0,0)==[0]
    for n in B.LOADS:
        for j,k in B.CELLS:
            K,A,L = boosted(n-4,j,k)
            T = bill(K,A,4)
            cap = B.rows.triple_cell(n-4,j,k)
            low = bill(K,A,0)
            assert 0<low<=T
            if n==4 and j in (25,27):
                assert L*T>cap
                if j==27:
                    assert L*low>2*cap
            values = cap/L,T,L*low/cap,L*T/cap
            print(n-4,j,k,*(values if "--exact" in sys.argv else
                           (f"{math.log2(x):.5f}" for x in values)),flush=True)

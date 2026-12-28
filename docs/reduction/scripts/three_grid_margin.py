"""Restricted direct witness in the units of the row budget."""
import importlib.util
import math
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

spec = importlib.util.spec_from_file_location("direct", Path(__file__).with_name("three_grid_direct.py"))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
S, B = D.S, D.B
rows = B.rows
CUBIC = (19,23,25,26,27)


@cache
def early(b,K,A):
    if b==28:
        return sum(p*Q(math.perm(K+A-i,r),512**r)*D.second(i,r,4)
                   for i,p in enumerate(D.direct("middle",K,A)) if p
                   for r in range(min(K+A-i,4)+1))
    return sum(p*early(b+4,i,0) for i,p in enumerate(D.direct("middle",K,A)) if p)


@cache
def improvement(t,w,g,v):
    return sum(D.departures(t,d,g,v)*D.gain(d)
               for d in range(8,min(20,4*((t-1)//4))))/(w<<(t+g))


def witness(i,j,k):
    # The separator caches rank shares by j, which uniquely determines b.
    S.CUT = b = (j//4+1)*4
    t,w,q = j+1,16<<k,i+4
    if w<<t < B.MOD:
        return Q(0)
    K,A,L = S.price(i,j,k)
    fixed = Q((w<<t)//B.MOD,w<<max(b,t+1))
    old = (w<<(t+2))*Q(1,2 if t==b else 4)*fixed**2
    new = 0
    for s in range(3):
        assert B.shapes.eligible_s(q,j,s,k,(0,None))
        D.validate(j,s)
        f,g = int(s!=0),B.shapes.near(s)
        def mass(a):
            return Q((w<<(t+a))//B.MOD,w<<(t+a))
        def rest(a):
            if t<12:
                return Q(0)
            return mass(a)-Q(math.ceil(Q(1<<(t+a-8),B.MOD)),w<<(t+a))
        idle = mass(f)*mass(1)+improvement(t,w,f,0)*mass(1)
        idle += rest(f)*improvement(t,w,1,1)
        idle += rest(f)*rest(1)*improvement(t,w,g,1<<g)/mass(0)
        new += (w<<(t+1+g))*D.first_views(j,s)*idle
    L *= new/old
    if b==28:
        assert (K,A,L)==D.boosted(i,j,k)
        assert early(b,K,A)==D.bill(K,A,4)
    return L*early(b,K,A)


def run(i):
    total = cubic = Q(0)
    affected = set()
    for j in range(28):
        for k in range(3):
            if not B.shapes.active(j,k):
                continue
            cost = witness(i,j,k)
            base = rows.triple_cell(i,j,k)
            excess = max(Q(0),cost-base)
            total += excess
            if j in CUBIC:
                cubic += excess
            if excess:
                affected.add((j,k))
            if excess or (not i and j in CUBIC):
                print(i,j,k,*(f"{float(x):.10g}" for x in (base,cost,excess)))
    reserve = Q(rows.RESERVE[i],2**32)
    debit = sum(rows.debit(i,k) for k in range(3))
    if i==0:
        expected = {(j,k) for j in CUBIC for k in range(3)} - {(25,2)}
        assert affected==expected | {(7,0),(18,0),(22,0)}
        assert reserve<cubic<total<reserve+debit
    else:
        assert not affected
    print(i,"budget",*(f"{float(x):.10g}" for x in (reserve,debit,cubic,total,reserve+debit-total)))


if __name__=="__main__":
    rows.self_check()
    for i in range(25):
        run(i)

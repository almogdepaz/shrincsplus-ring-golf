"""Separating prefix coefficient before evaluating the continuation table."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math
import sys

spec = importlib.util.spec_from_file_location("blocks",Path(__file__).with_name("three_grid_blocks.py"))
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
M = 2049
CUT = 28


@cache
def rank_share(j):
    share = Q(1)
    for block in range(CUT//4):
        name = ("top","second")[block] if block < 2 else "middle"
        w = B.words(name)
        if block < j//4:
            good = sum(c*c for c in w.values())
        else:
            assert block == j//4
            good = sum(c*d for x,c in w.items() for y,d in w.items()
                       if all((y[r] < x[r]) == (r == j%4) for r in range(4)))
        assert good > 0
        share *= Q(good,sum(w.values())**2)
    return share


def no_service(delta):
    # At the failed date, the target takes 0. delta is the helper difference
    # at the following site, so the sibling is at relative site 1.
    assert delta != 1 and (delta+1)%M != 1 and (delta-1)%M != 1
    assert not {2,3}.intersection({2*delta%M,(2*delta+1)%M})


def geometry(j):
    t = j+1
    assert 4*((t+3)//4)==CUT
    for v in range(3):
        destination = (2+1-(1024+v))%M
        delta,turn = divmod(destination,2)
        no_service(delta)
        assert 2*delta+turn==destination
        # Target takes 0 at t when inside the prefix. Pick 0 after the
        # first marker step except for the near label's forced 1.
        for target_tail in range(1 << max(0,CUT-t-1)):
            offset = delta if CUT==t else destination
            for i in range(t+1,CUT):
                offset = (2*offset + int(v==2 and i==t+1)
                          - ((target_tail >> (i-t-1))&1))%M
            assert offset
    span = 1 << (CUT-t)
    for x in range(span):
        for y in range(span):
            no_service((64+x-y)*pow(span,-1,M)%M)


def price(i,j,k):
    q,w,t = i+4,16 << k,j+1
    H = q+1
    K = 1+int(t==CUT)
    A = H-K-2
    # With B=C=D=0 there can be no marked returns, even with an extra.
    assert K+A > H-3
    assert B.shapes.eligible_s(q,j,2,k,(0,None))
    assert B.shapes.fraction_s(q,j,(0,None)) == 1
    assert B.shapes.near(2)==1
    geometry(j)
    alpha = Q(1,2 if t==CUT else 4)
    root = w << CUT
    count = (w << t)//M
    hot_or_fresh = Q(1,root)
    idle = Q(count,w << max(CUT,t+1))
    near = Q(count,root)
    quiet = Q(root//M,root)
    cost = (w << (t+1))*2
    scale = B.rows.weight(i,k)*B.rows.unit_cap(k)*math.prod(range(q-3,q+1))
    grid = (scale*cost*alpha*rank_share(j)*math.factorial(A)*
            hot_or_fresh**2*idle**2*near*quiet**(q-4))
    assert grid > 0
    return K,A,grid



@cache
def word_pass(name,K):
    w = B.words(name)
    radix = sum(w.values())
    total = 0
    for x,c in w.items():
        h = B.hits(name,x)
        total += c*sum(B.sign(s)*(radix-h[s])**K for s in range(16))
    assert 0 < total <= radix**(K+1)
    return Q(total,radix**(K+1))


@cache
def straight(K,A):
    # Keep only direct zero-hole words and no delayed appointments.
    # Each A arrival visits the sibling at its chosen slot, then leaves.
    guard = sum(c*(1020-a)**K for (_,a),c in B.guard_polynomial().items())
    guard = Q(guard,1020**(K+1))
    assert 0 < guard < 1 and 1<=K<=2
    return (Q(2**A,math.factorial(A)) * word_pass("middle",K) *
            word_pass("last",K)**3 * guard / 16**(4*K))


def contact(j):
    # Current witness. At t=b the marker has not been released yet.
    if j==27:
        assert {(2*y+a)%M for y in (1026,1027,1028) for a in range(2)} >= set(range(4,8))
        assert (2*1026+1)%M==4 and (2*1026)%M==3
        return
    # All targets in the witness have target turns j and j+1 equal to zero.
    offsets = {3,4}
    if j==24:
        offsets = {2*x+a-b for x in offsets for a in range(2) for b in range(2)}
    assert 3<=min(offsets)<=max(offsets)<=9
    for slot in range(4):
        for x in offsets:
            assert 1 < 2*x < M-1
            for grade in range(8):
                if grade and slot+grade+2>4:
                    continue
                for gen in ([grade,grade+1] if grade else [0]):
                    width = 1 << gen
                    for bit in range(2):
                        for point in range(width//2+1):
                            site = ((1024+point) if bit else
                                    2*width-1-(1024+point))%M
                            assert not 2*width*x <= site < 2*width*(x+1)
        offsets = {2*x+a-b for x in offsets for a in range(2) for b in range(2)}


def figures(i,j,k):
    contact(j)
    K,A,v = price(i,j,k)
    cap = B.rows.triple_cell(i,j,k)
    branch = straight(K,A)
    return (v,cap/v,branch,v*branch/cap)


if __name__ == "__main__":
    for n in B.LOADS:
        for j,k in B.CELLS:
            values = figures(n-4,j,k)
            print(n-4,j,k,*(values if "--exact" in sys.argv else
                           (f"{math.log2(x):.3f}" for x in values)))

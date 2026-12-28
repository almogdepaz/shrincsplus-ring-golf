"""Two-sided forward interval for the retained First schedules."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyCheck as check
import Uniform2754WorkerThreeLarge as large

GRID = 2**256
DEN = check.DEN
assert DEN & (DEN-1) == 0
SHIFT = DEN.bit_length()-1


def contract(u, q, j, old, e, rates, guards, H, front):
    # Each integer holds a lower and upper numerator in two separate fields.
    # Instead of relying on a fixed bit width, store the bounds as a pair.
    events = check.cases(front, j)
    total = 128 * sum(front)
    assert sum(events.values()) == total
    if not total:
        return F(0), F(0)
    normal = events[-1, -1]
    # Track the previous three activity flags and whether the exit cap
    # of the preceding bracket has been exceeded. Each state maps the
    # entering count to (unused low/high, used low/high).
    state = {(0, not old): {}}
    for c in range(min(q,33)+1):
        x = GRID * comb(q,c) * (u-1)**(q-c)
        state[0, not old][c] = (x, x, x*normal, x*normal)
    for b in range(11):
        i = 4*b
        book = (0,1,2,2,2,2,2,2,3,3,3)[b]
        add = 2 if u == 16 and b == 0 else 0
        lo, hi = (old+add,e+add) if b < 9 else (33,33)
        operators = {}
        out = {}
        for (f, over), incoming in state.items():
            hits = rates[f//2][i:i+4]
            support = sum(1 << t for t,p in enumerate(hits) if p)
            p = ceil(F(max(hits),check.A.U))
            if (p,support) not in operators:
                operators[p,support] = check.matrix(book,support,p,lo,hi,events,i,j,H)
            for c,h,active,cross,x,y in operators[p,support]:
                if c not in incoming:
                    continue
                v,V,z,Z = incoming[c]
                assert x >= 0 and y >= 0
                tag = (2*f+active)%8, over or cross
                cell = out.setdefault(tag,{}).setdefault(h,[0,0,0,0])
                cell[0] += x*v
                cell[1] += x*V
                cell[2] += x*z+y*v
                cell[3] += x*Z+y*V
        for group in out.values():
            for h,(v,V,z,Z) in group.items():
                group[h] = (v >> SHIFT, -(-V >> SHIFT), z >> SHIFT, -(-Z >> SHIFT))
        state = out
    lower = upper = F(0)
    for (f,over), group in state.items():
        if over:
            terminal = check.guardend(guards[f//4])
            for h,(_,_,z,Z) in group.items():
                lower += z*terminal[h]
                upper += Z*terminal[h]
    den = GRID * u**q * 128 * check.I.SCALE
    assert 0 <= lower <= upper
    return lower/den, upper/den


def run(middle):
    weights = large.early.weights()
    counts = Counter()
    minimum = F(1)
    width = F(0)
    cases = 0
    for q in range(29,46):
        for u,first in ((16,7),(32,6),(64,5)):
            lo = hi = F(0) if middle else large.blocks.spill(u,q)
            for triple in (True,False):
                old = 0
                for e in check.EXITS:
                    for j in range(26 if middle else first-2 if triple else 0,36 if middle else 26):
                        r,rates,g,H,_,_ = check.A.dated(u,q,e,j,triple)
                        if middle:
                            g = tuple(x+large.extra(j,triple) for x in g)
                        front = check.I.upper(q,r,max(0,first-j-1),triple)
                        a,b = contract(u,q,j,old,e,rates,g,H,front)
                        lo += a
                        hi += b
                        cases += 1
                    old = e
            w = weights[u,q]
            t = ceil(w*hi)
            assert t-1 < w*lo <= w*hi <= t
            minimum = min(minimum,w*lo-(t-1),t-w*hi)
            width = max(width,w*(hi-lo))
            counts[u] += t
            print(u,q,t,flush=True)
    print("Totals",counts,"cases",cases,"slack (millionths)",int(minimum*10**6),
          "max interval (trillionths, up)",ceil(width*10**12))
    assert counts == (dict(zip((16,32,64),(5551413,3702880,32093))) if middle else
                      dict(zip((16,32,64),(211675572,177127020,1690047))))


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in (["early"],["middle"]):
        raise SystemExit("Run with assertions enabled and argument early or middle")
    run(sys.argv[1] == "middle")

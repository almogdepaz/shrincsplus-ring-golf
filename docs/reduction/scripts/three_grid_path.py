"""Carry aligned helpers forward through six blocks. All estimates rational."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("blocks", Path(__file__).with_name("three_grid_blocks.py"))
B = importlib.util.module_from_spec(spec)
spec.loader.exec_module(B)
LIMIT = 9
SCALE = 1 << 150


def fresh(t, w):
    # Probability of a specific nonzero alias 2*delta in +/-1 or +/-3.
    if t < 0 or 2*((w << t)-1) < 2048:
        return Q(0)
    initial = Q(((w << t)+2048)//2049, (w-1) << t)
    return max(initial, Q(1, 512) if t >= 10 else Q(0))


def records(block, w):
    # (input alignment, free hits, ranked hits, output alignment) -> mass
    paths = Counter()
    paths[0, 0, 0, 0] = Q(1)
    for d in range(4):
        t = block*4+d
        paths[0, 1 << d, 0, 0] += fresh(t, w)/2 + fresh(t+1, w)
        paths[0, 0, 1 << d, 0] += fresh(t, w)/2
        for live, mass in [(0, fresh(t-1, w)/2), (1, Q(int(d == 0)))]:
            for r in range(d, 5):
                free = 1 << r if r < 4 else 0
                ranked = (1 << r) - (1 << d)
                paths[live, free, ranked, int(r == 4)] += mass / (1 << (min(4,r+1)-d))
    return {k:v for k,v in paths.items() if v}


@cache
def kernel(block, w):
    name = ("top", "second")[block] if block < 2 else "middle"
    words = B.words(name)
    radix = sum(words.values())
    paths = records(block,w)
    den = math.lcm(*(q.denominator for q in paths.values()))
    co = Counter()
    for subset in range(16):
        p = Counter()
        for (live, free, ranks, out), q in paths.items():
            if not free & subset:
                p[2*live+out, ranks & subset] += int(den*q)
        for x, count in words.items():
            h = B.hits(name, x)
            a = [0]*4
            for (index, mask), mass in p.items():
                a[index] += mass*(radix-h[mask])
            co[tuple(a)] += B.sign(subset)*count
    return {k:v for k,v in co.items() if v}, den*radix, radix


def discard_high(total, v, divisor):
    # Outward round, retaining the unconditional mass of discarded histories.
    assert min(v) >= 0 and total >= sum(v)
    return ([(x*SCALE + divisor-1)//divisor for x in v],
            (SCALE*(total-sum(v)) + divisor-1)//divisor)


def first(n, w):
    # Initial equal owner is independent per helper. There are no aliases.
    cap = min(n,LIMIT)
    v = [0]*(cap+1)
    total = 0
    for (c,d,a,b), mult in kernel(0,w)[0].items():
        x, y = c*(w-1)+a, b
        total += mult*(x+y)**n
        for r in range(cap+1):
            v[r] += mult*math.comb(n,r)*x**(n-r)*y**r
    _, den, radix = kernel(0,w)
    return discard_high(total,v,radix*(den*w)**n)


def mul(v, x, y):
    return [x*v[0]] + [x*v[i]+y*v[i-1] for i in range(1,len(v))]


def advance(n, v, block, w):
    # Evaluate sum_l v[l] (a+bz)^l (c+dz)^(n-l) through z^cap and at 1.
    cap = len(v)-1
    out = [0]*(cap+1)
    total = 0
    co, den, radix = kernel(block,w)
    for (c,d,a,b), mult in co.items():
        u = [v[-1]]+[0]*cap
        power = [1]+[0]*cap
        s, p = v[-1], 1
        for coeff in reversed(v[:-1]):
            p *= c+d
            s = (a+b)*s + coeff*p
            power = mul(power,c,d)
            u = [x+coeff*y for x,y in zip(mul(u,a,b),power)]
        tail = n-cap
        total += mult*s*(c+d)**tail
        for i in range(min(cap,tail)+1):
            m = mult*math.comb(tail,i)*c**(tail-i)*d**i
            for j in range(cap-i+1):
                out[j+i] += m*u[j]
    return discard_high(total,out,SCALE*radix*den**n)

@cache
def stages(n,k):
    w = 16 << k
    v, lost = first(n,w)
    baseline = B.prefix("top",Q(1,w))[n]
    assert baseline <= Q(sum(v)+lost,SCALE) <= baseline+Q(len(v)+1,SCALE)
    results = []
    for b in range(6):
        if b:
            v, extra = advance(n,v,b,w)
            lost += extra
        result = Q(sum(v)+lost,SCALE)
        results.append((result, Q(lost,SCALE)))
    return results



def ratios(n,j,k):
    shapes, rows = B.shapes, B.rows
    charges = [0]*6
    for s in range(3):
        base = [j+1+g for g in (int(s != 0), 1, shapes.near(s))]
        for q in shapes.SHAPES:
            if not shapes.eligible_s(n,j,s,k,q):
                continue
            e, extra = q
            depths = base + ([] if extra is None else [j+e+1+extra[0]])
            last = max(depths+[depths[2]+1])
            mass = shapes.mult(n,q)*shapes.fraction_s(n,j,q)*B.terminal(n,last)
            for b in range(6):
                charges[b] += mass*math.prod(min(B.spread(t-4*(b+1)),Q(1,512))
                                             for t in depths)
    factor = rows.unit_cap(k)*rows.weight(n-4,k)*n*(n-1)*(n-2)/rows.triple_cell(n-4,j,k)
    return [cost*factor*v for cost,(v,_) in zip(charges,stages(n,k))]


def check_geometry():
    # Doubled relative coordinates immediately after a departure or single hit.
    exits = {2,3,4,-2,-3,-4}
    states = {x % 2049 for x in exits}
    for d in range(1,9):
        states = {(2*x+2*a) % 2049 for x in states for a in (-1,0,1)}
        assert not states.intersection({0,1,3,2046,2048})
        for g in range(d):
            width = 1 << g
            for q in range(1024-2*width+1,1025):
                assert min(q,2049-q) > 3*(1 << d)-1
    # At width 1024, an extreme difference has the wrong orientation.
    for y in range(1024):
        side = 1-2*(y%2)
        x = (y+3*side*pow(2,-1,2049))%2049
        assert x >= 1024


if __name__ == "__main__":
    check_geometry()
    for n in B.LOADS:
        for j,k in B.CELLS:
            assert all(lost*100000 < v for v,lost in stages(n,k))
            print(n-4,j,k,*(f"{math.log2(v):+.2f}" for v in ratios(n,j,k)),flush=True)

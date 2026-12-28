"""Rational path relaxation for the five pilot cells. No sampled tickets."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import importlib.util
import math
import re

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("head", HERE / "three_grid_head.py")
H = importlib.util.module_from_spec(spec)
spec.loader.exec_module(H)
rows, shapes = H.rows, H.shapes
MOD = 2049
CELLS = [(25, 0), (25, 1), (24, 1), (24, 2), (27, 2)]
LOADS = (4, 16, 28)


@cache
def words(name):
    text = (HERE.parents[2] / "src/Alias29Alphabet.lean").read_text()
    raw = int(re.search(rf"^def {name} : Nat := (0x[\da-fA-F]+)", text, re.M)[1], 16)
    size = dict(top=255, second=255, middle=1445, last=2025, guard=255)[name]
    assert 0 < raw < 1 << (16 * size)
    counts = Counter()
    for i in range(size):
        w = (raw >> (16*i)) & 65535
        v = tuple((w >> (4*d)) & 15 for d in range(4))
        if name == "guard":
            v = (v[0], v[1], w >> 8)
            assert sum(v) == 22
        else:
            assert sum(v) == dict(top=8, second=9, middle=12, last=12)[name]
        counts[v] += 1
    return counts


def subsets(s):
    v = s
    while v:
        yield v
        v = (v - 1) & s
    yield 0


def sign(s):
    return -1 if s.bit_count() % 2 else 1


def step(x, b):
    return (2*x + b) % MOD


@cache
def hits(name, target):
    # counts of helper words hitting any requested digit in a given subset
    mask = [0]*16
    for y, count in words(name).items():
        mask[sum(1 << d for d in range(4) if y[d] >= target[d])] += count
    for b in (1, 2, 4, 8):
        for u in range(16):
            if u & b:
                mask[u] += mask[u ^ b]
    return tuple(mask[15] - mask[15 ^ s] for s in range(16))


def fixed_block(name, n, required, forbidden=()):
    """Each clause is (digit index, iterable of eligible helper indices)."""
    w = words(name)
    radix = sum(w.values())
    coeff = Counter()
    for subset in subsets((1 << len(required))-1):
        masks = [0]*n
        selected = [c for i, c in enumerate(required) if subset & (1 << i)]
        for digit, helpers in [*forbidden, *selected]:
            for index in helpers:
                masks[index] |= 1 << digit
        coeff[tuple(sorted(masks))] += sign(subset)
    total = 0
    for target, count in w.items():
        h = hits(name, target)
        total += count * sum(c * math.prod(radix-h[d] for d in masks)
                             for masks, c in coeff.items() if c)
    return Q(total, radix**(n+1))


@cache
def prefix_paths(bits, first):
    # Each of four dates requires BOTH pair clauses. Direct covers both.
    paths = Counter()
    positions = set()
    for start in ([0] if first else range(MOD)):
        for turns in range(16):
            x, y, free, ranked = start, 0, 0, 0
            for d in range(4):
                a, b = (turns >> d) & 1, (bits >> d) & 1
                sibling = step(y, 1-b)
                if step(x, 1-a) == sibling:
                    ranked |= 1 << d
                x, y = step(x, a), step(y, b)
                for v in range(2):
                    if step(sibling, v) in (step(x, 0), step(x, 1)):
                        free |= 1 << (2*d+v)
            if free or ranked:
                paths[free, ranked] += 1
                positions.add(start)
    return paths, len(positions)


@cache
def profiles(bits, first):
    paths, npos = prefix_paths(bits, first)
    coeff = Counter()
    for subset in range(256):
        dates = sum(1 << d for d in range(4) if subset & (3 << (2*d)))
        p = [0]*16
        for (free, ranked), count in paths.items():
            if free & subset:
                p[0] += count
            elif ranked & dates:
                p[ranked & dates] += count
        coeff[tuple(p)] += sign(subset)
    return [(tuple((d, c) for d, c in enumerate(p) if c), m)
            for p, m in coeff.items() if m], npos


@cache
def prefix(name, atom):
    first = name == 'top'
    w = words(name)
    radix = sum(w.values())
    den = 16 * radix * atom.denominator
    total = Counter()
    for bits in range(1 if first else 16):
        co, npos = profiles(bits, first)
        assert npos * atom <= 1
        for target, multiplicity in w.items():
            h = hits(name, target)
            for p, mult in co:
                num = sum(count * (h[d] if d else radix) for d, count in p)
                total[den - atom.numerator * num] += multiplicity * mult
    ans = {}
    for n in LOADS:
        ans[n] = Q(sum(c * x**n for x, c in total.items()),
                   radix * (1 if first else 16) * den**n)
        assert 0 < ans[n] < 1
    return ans


def last_paths(bits):
    """Classify only trajectories with an ordinary hit or guard contact."""
    touches = {d * pow(4, -1, MOD) % MOD for d in range(-3, 4)}
    hist = Counter()
    support = {}
    for turns in range(64):
        codes = {}
        def start(t, site, flip):
            prefix = reverse(turns,t) ^ int(flip)
            return (site - prefix) * pow(2, -t, MOD) % MOD
        for d in range(4):
            side = 1 - ((bits >> d) & 1)
            # bits is a chronological bit string encoded low digit first.
            ray = 2*reverse(bits,d) + side
            a = start(d+1, ray, True)
            codes[a] = codes.get(a, 0) | (16 << d)
            for t in range(d+2, 7):
                ray = 2*ray + side
                a = start(t, ray, True)
                codes[a] = codes.get(a, 0) | (1 << d)
            a = start(6, ray, False)
            codes[a] = codes.get(a, 0) | (1 << d)
        for diff in touches:
            a = start(4, reverse(bits,4)+diff, False)
            codes.setdefault(a, 0)
        for a, code in codes.items():
            diff = (16*a + reverse(turns,4) - reverse(bits,4)) % MOD
            if diff in touches and diff:
                assert code == 0
            if not diff:
                key = (turns % 16, a)
                assert support.setdefault(key, code) == code
            hist[code & 15, code >> 4, diff == 0] += 1
    return hist


def reverse(bits, d):
    return sum(((bits >> t) & 1) << (d-1-t) for t in range(d))


@cache
def joint_ordinary():
    w = words("last")
    result = Counter()
    for bits in range(16):
        paths = last_paths(bits)
        assert sum(paths.values()) <= 128 * 64
        for subset in range(16):
            co = Counter()
            for (free, ranked, aligned), count in paths.items():
                if free & subset:
                    co[0, aligned] += count
                elif ranked & subset:
                    co[ranked & subset, aligned] += count
            for target, mult in w.items():
                h = hits("last", target)
                used = [0, 0]
                for (d, aligned), count in co.items():
                    used[aligned] += count * (h[d] if d else 2025)
                result[sum(used), used[1]] += sign(subset) * mult
    return {k: v for k, v in result.items() if v}



def end(x, u, v):
    m = step(x, u)
    return m, step(x, 1-u), step(m, v), step(m, 1-v)


def columns():
    # Affects -> Touches: 4*start = i-j modulo 2049 for i,j in 0..3.
    for diff in range(-3, 4):
        x = diff * pow(4, -1, MOD) % MOD
        for u, v in product(range(2), repeat=2):
            yield end(x, u, v)


def guard_mask(helper, target, word, goal):
    m, o, l, s = helper
    _, opp, leaf, sib = target
    a, b, c = goal
    d, e, _ = word
    pair = (step(m, 0), step(m, 1))
    x0, x1 = step(opp, 0) in pair, step(opp, 1) in pair
    S = l == sib or (s == sib and b <= e)
    T = (l == leaf and c <= word[2]) or (s == leaf and e == 13 and c == 0)
    R = m == opp or (o == opp and a <= d)
    return S + 2*T + 4*R + 8*x0 + 16*x1


def guard_terms():
    for mask, coeff in ((7, 1), (27, 1), (31, -1)):
        for subset in subsets(mask):
            yield subset, sign(subset) * coeff


def fixed_guard(helpers, target):
    """Inputs are end() tuples. Average only the terminal ranks."""
    w = words("guard")
    total = 0
    for goal, mult in w.items():
        tables = []
        for helper in helpers:
            counts = Counter()
            for word, count in w.items():
                counts[guard_mask(helper, target, word, goal)] += count
            tables.append(counts)
        for subset, coeff in guard_terms():
            total += mult * coeff * math.prod(
                sum(c for m, c in table.items() if not m & subset)
                for table in tables)
    return Q(total, 255**(len(helpers)+1))


@cache
def guard_polynomial():
    w = words("guard")
    result = Counter()
    for u, v in product(range(2), repeat=2):
        target = end(0, u, v)
        for goal, mult in w.items():
            table = [0]*32
            aligned = [0]*32
            for index, helper in enumerate(columns()):
                for word, count in w.items():
                    mask = guard_mask(helper, target, word, goal)
                    table[mask] += count
                    if 12 <= index < 16:
                        aligned[mask] += count
            assert sum(table) == 7*4*255
            for z in (1, 2, 4, 8, 16):
                for mask in range(32):
                    if mask & z:
                        table[mask] += table[mask ^ z]
                        aligned[mask] += aligned[mask ^ z]
            for subset, coeff in guard_terms():
                key = table[31]-table[31 ^ subset], aligned[31]-aligned[31 ^ subset]
                result[key] += mult * coeff
    return {k:v for k,v in result.items() if v}


def spread(d):
    assert d >= 0
    n = 1 << d
    return Q((n + MOD - 1) // MOD, n)


@cache
def tail(atom):
    # Avoiding both types of hits on one trajectory includes the overlap
    # where its site at 44 equals the target's. Sum over independent helpers.
    den = 64*2025*1020
    scale = atom.denominator*den
    assert atom.numerator == 1 and atom <= Q(1, 128)
    table = guard_polynomial()
    totals = [0]*3
    for (u, v), mult in joint_ordinary().items():
        subtotal = [0]*3
        base = scale-u*1020
        for (h, a), c in table.items():
            if c:
                x = base - h*(64*2025) + a*v
                assert 0 <= x <= scale
                v5 = x**5
                v12 = v5*v5*x*x
                v17 = v5*v12
                subtotal[0] += c*v5
                subtotal[1] += c*v17
                subtotal[2] += c*v17*v12
        for i in range(3):
            totals[i] += mult*subtotal[i]
    vals = {n: Q(t, 16*2025*1020*scale**(n+1)) for n,t in zip(LOADS, totals)}
    assert all(0 < v < 1 for v in vals.values())
    return vals


def terminal(n, last):
    # Cap by the preceding dyadic level if the interval is longer than 2048.
    return tail(max(Q(1,2048), spread(40-last)))[n]


def price(i, j, k):
    n = i+4
    first = prefix("top", Q(1, 16 << k))[n]
    middle = prefix("middle", spread(8))[n]
    total = 0
    for s in range(3):
        depths = [j+1+g for g in (int(s != 0), 1, shapes.near(s))]
        mass = math.prod(spread(t-16) for t in depths)
        for e, extra in shapes.SHAPES:
            q = e, extra
            if not shapes.eligible_s(n, j, s, k, q):
                continue
            bound = first * middle * mass
            last = max(depths + [depths[2]+1])
            if extra is not None:
                t = j+e+1+extra[0]
                bound *= spread(t-16)
                last = max(last, t)
            total += (shapes.mult(n, q) * shapes.fraction_s(n, j, q)
                      * bound * terminal(n, last))
    charge = total * rows.unit_cap(k) * rows.weight(i, k) * n*(n-1)*(n-2)
    return charge / rows.triple_cell(i, j, k)


if __name__ == "__main__":
    for n in LOADS:
        print(n-4, *(f"{math.log2(price(n-4,j,k)):+.2f}" for j,k in CELLS))

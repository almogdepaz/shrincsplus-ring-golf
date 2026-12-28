"""Exact Python mirror of Uniform2754IncompleteAreaWindowCheck (no elab).

Computes, for an area window, the per-level offsets base0, the bank bit length len,
and the two literal outputs (A, B) of `Area.check gap A B`, then emits a Lean module
whose only proof is `decide +kernel` on that Boolean.

Every function transliterates the Lean definition of the same name, with Nat
subtraction truncated at zero (`nsub`).  `nodeTables` computes the coefficients I, E of one lane
at the node e = 8 from `Stem.Layout.capFee` (Uniform2754IncompleteAreaNodeFee), rounded up, so
they meet the hypotheses of `capIE`.

Usage: python3 -I -B tools/incomplete_area_window_gen.py window.json > Window.lean
The JSON gives w t k s0 L h m p Q bits work shift gap, and either I and E (lane x level x layer)
or `lanes`, one {"base": [num, den], "x": [num, den]} per lane.
"""
import json
import sys
from fractions import Fraction


def nsub(a, b):
    return a - b if a > b else 0


def log2(n):
    return n.bit_length() - 1 if n > 0 else 0


# SideWide / SideEval
def ones(w, n):
    return nsub(1 << (n * w), 1) // nsub(1 << w, 1)


def distances(w, n):
    return nsub(n << (n * w), ones(w, n) << w) // nsub(1 << w, 1)


def flags(o, z):
    return (z & (o << 16)) >> 16


def sub0(o, x, y):
    z = nsub((o << 16) + x, y)
    return z & (flags(o, z) * 65535)


def reduceW(o, x):
    return nsub(x, flags(o, x + o * (65536 - 2049)) * 2049)


def residue(w, n, i):
    o = ones(w, n)
    r = reduceW(o, nsub(3074 * o, distances(w, n)))
    for _ in range(i):
        r = reduceW(o, reduceW(o, 2 * r + 1024 * o))
    return r


# AreaWidePack
def areaSpan(j, i):
    return (2 ** (nsub(11, j) + i)) % 2049


def areaQuot(j, i):
    return (2 ** (nsub(11, j) + i)) // 2049


def areaStart(w, n, j, i, res):
    o = ones(w, n)
    return reduceW(o, res[i] + o * nsub(2049, areaSpan(j, i)))


def areaHits(w, n, L, j, i, res):
    o = ones(w, n)
    s = areaSpan(j, i)
    t = L * 2 ** i + 1
    a = areaStart(w, n, j, i, res)
    v = sub0(o, t * o, a)
    u = sub0(o, a + s * o, 2049 * o)
    return nsub(v, sub0(o, v, s * o)) + nsub(u, sub0(o, u, t * o))


def areaMass(w, n, L, j, i, res):
    return (L * 2 ** i + 1) * areaQuot(j, i) * ones(w, n) + areaHits(w, n, L, j, i, res)


def below(o, z, s):
    c = sub0(o, s * o, z)
    return nsub(c, sub0(o, c, o))


def areaEnds(w, n, L, j, i, res):
    o = ones(w, n)
    s = areaSpan(j, i)
    a = areaStart(w, n, j, i, res)
    return (2 * areaQuot(j, i) * o + below(o, reduceW(o, nsub(2049 * o, a)), s)
            + below(o, reduceW(o, nsub((L * 2 ** i + 2049) * o, a)), s))


def areaBank(w, n, L, I, E, j, h, res):
    acc = 0
    for i in range(h):
        m = areaMass(w, n, L, j, i, res)
        e = areaEnds(w, n, L, j, i, res)
        acc = acc + nsub(m, e) * I(j, i) + e * E(j, i)
    return acc


# SideNumbers / SideIndex / SideCoefficient
def radius(b):
    return nsub(b, b & nsub(b, 1))


def start(b):
    return nsub(b, 2 * radius(b))


def decode(b):
    r = radius(b)
    return (nsub(10, log2(r)), b // r // 2 if r else 0)


def base(j, x, p):
    d = min(x, nsub(1024, x))
    if j == 10 and d < 512:
        den = max(24, 2 ** (1 + log2(2 * d + 1)))
        return (p * den + 1000, 1000 * den)
    if j < 10 and (x == 0 or x == 2 ** j):
        half = 2 ** nsub(10, j)
        return (p * max(half, 24), 1000 * half)
    return (p, 1000)


def upward(a, d):
    return nsub(a + d, 1) // d


def guard(w, n, k, z):
    return (z & (ones(w, n) * nsub(2 ** k, 1))) == z


def plane(w, n, k, rates, i):
    return ((rates >> i) & ones(w, n)) * nsub(1 << k, 1)


def product(w, n, k, rates, v, lo, ln):
    acc = 0
    for i in range(ln):
        acc += (v & plane(w, n, k, rates, lo + i)) << (lo + i)
    return acc


def roundUp(w, n, k, shift, z):
    o = ones(w, n)
    return ((z + o * nsub(1 << shift, 1)) >> shift) & (o * nsub(1 << k, 1))


def tally(a, xs):
    return sum(v for (x, v) in xs if a <= x)


# Sweep (Win)
def insertEnd(b, v, live):
    out = []
    for idx, (y, z) in enumerate(live):
        if start(y) <= start(b):
            return out + [(b, v)] + live[idx:]
        out.append((y, z))
    return out + [(b, v)]


def trim(hi, live):
    for idx, (y, z) in enumerate(live):
        if start(y) <= hi:
            return live[idx:]
    return []


def prices(charge, items, v):
    out = []
    for (x, z) in items:
        out.append((x, charge(v)))
        v = v + z
    out.append((0, charge(v)))
    return out


def lookup(a, items):
    for (x, v) in items:
        if x <= a:
            return v
    return 0


def collect(stride, r, lo, hi, live):
    out = []
    for (y, z) in live:
        if lo <= start(y):
            out.append((start(y), lookup(hi, z) << (nsub(y, r) * stride)))
        else:
            break
    return out


class Area:
    def __init__(self, P):
        self.__dict__.update(P)
        if isinstance(self.m, int):
            self.m = [self.m] * self.t
        self._mask = {}
        self.Itab = P["I"]
        self.Etab = P["E"]
        self.res = None
        self._bank = {}
        self._delta = {}

    def Ifun(self, l):
        return lambda j, i: self.Itab[l][j][i]

    def Efun(self, l):
        return lambda j, i: self.Etab[l][j][i]

    @property
    def last(self):
        return nsub(self.s0 + self.k, 1)

    @property
    def size(self):
        return self.k * self.t

    @property
    def scale(self):
        return 2 ** self.bits

    def bank(self, j):
        if j not in self._bank:
            tw = self.t * self.w
            if self.res is None:
                self.res = [residue(tw, 2048, i) for i in range(self.h)]
            acc = 0
            for l in range(self.t):
                acc += areaBank(tw, 2048, self.L, self.Ifun(l), self.Efun(l), j, self.h, self.res) << (l * self.w)
            self._bank[j] = acc
        return self._bank[j]

    def delta(self, j):
        if j not in self._delta:
            self._delta[j] = nsub(self.bank(j), self.base0[j] * ones(self.w, 2048 * self.t))
        return self._delta[j]

    def deltaAt(self, j):
        return self.delta(min(j, 10))

    def slice(self, e, j):
        tw = self.t * self.w
        return ((self.deltaAt(j) << (2048 * tw)) >> (nsub(self.s0 + 2048, e) * tw)) % 2 ** (self.size * self.w)

    def fits(self, _e, z):
        return guard(self.w, self.size, self.work, z)

    def coef(self, e):
        d = decode(e)
        a = base(d[0], d[1], self.p)
        return (upward(a[0] * 2 ** self.shift, a[1]), upward(a[0] * 2 ** self.shift, a[1] * self.Q))

    def mask(self, j):
        j = min(j, 10)
        if j not in self._mask:
            full = (1 << self.w) - 1
            self._mask[j] = sum((full if self.m[i % self.t] <= j else 0) << (i * self.w)
                                for i in range(self.size))
        return self._mask[j]

    def cost(self, e, v):
        j = decode(e)[0]
        u = v & self.mask(j)
        c = self.coef(e)
        pr = product(self.w, self.size, self.work, self.slice(e, j), u, 0, self.len)
        return roundUp(self.w, self.size, self.work + 10, self.shift,
                       c[0] * u + c[1] * (self.base0[j] * u + pr))

    def seed(self, r):
        if self.s0 <= r < self.s0 + self.k:
            return (self.scale * ones(self.w, self.t)) << (nsub(r, self.s0) * self.t * self.w)
        return 0

    def advance(self, gap, r, s):
        row, live, ok = s
        live = insertEnd(r + 1, prices(lambda v: self.cost(r + 1, v), row, self.seed(r + 1)), trim(r + gap, live))
        lower = 0 if r == 0 else nsub(start(r), gap) + gap + 1
        row = collect(0, r, lower, r + gap, live)
        return (row, live, ok and self.fits(r, self.seed(r) + tally(0, row)))

    def sweep(self, gap):
        s = ([], [], True)
        for r in range(self.last - 1, -1, -1):
            s = self.advance(gap, r, s)
        return s

    def roots(self, gap, s):
        rest = [e for e in s[1] if e[0] != 1024]
        return (self.seed(0) + tally(0, s[0]), self.seed(0) + tally(0, collect(0, 0, 0, gap, rest)))


def unitBound(L, I, E, j, h):
    return sum((L * 2 ** i + 1) * (areaQuot(j, i) + 1) * (I(j, i) + E(j, i)) for i in range(h))


def digits(w, n, z):
    m = (1 << w) - 1
    return [(z >> (i * w)) & m for i in range(n)]


def calibrate(A):
    """Set base0 to the least bank digit per level and len to the bit length of the spread."""
    n = 2048 * A.t
    base0, spread = [], 0
    for j in range(11):
        ds = digits(A.w, n, A.bank(j))
        lo = min(ds)
        base0.append(lo)
        spread = max(spread, max(ds) - lo)
    A.base0 = base0
    A.len = max(1, spread.bit_length())
    A._delta = {}


def lean_list(xs):
    return "[" + ",".join(str(x) for x in xs) + "]"


def emit(A, gap, name, ns):
    s = A.sweep(gap)
    if not s[2]:
        raise SystemExit("row guard fails: raise work")
    out = A.roots(gap, s)
    I3 = "[" + ",".join("[" + ",".join(lean_list(r) for r in lane) + "]" for lane in A.Itab) + "]"
    E3 = "[" + ",".join("[" + ",".join(lean_list(r) for r in lane) + "]" for lane in A.Etab) + "]"
    return f"""import Uniform2754IncompleteAreaWindowCheck
/-! Generated by opus-h1 gen/area_window.py: one area window, checked by `decide +kernel`. -/
namespace {ns}
open Uniform2754.SideEval.Wide.Win
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def tableI : List (List (List ℕ)) := {I3}
def tableE : List (List (List ℕ)) := {E3}

def area : Area where
  w := {A.w}
  t := {A.t}
  k := {A.k}
  s0 := {A.s0}
  L := {A.L}
  h := {A.h}
  m := fun l => {lean_list(A.m)}.getD l 0
  p := {A.p}
  Q := {A.Q}
  I := fun l j i => ((tableI.getD l []).getD j []).getD i 0
  E := fun l j i => ((tableE.getD l []).getD j []).getD i 0
  bits := {A.bits}
  work := {A.work}
  len := {A.len}
  shift := {A.shift}
  base0 := fun j => {lean_list(A.base0)}.getD j 0

theorem {name} : area.check {gap} {hex(out[0])} {hex(out[1])} = true := by
  decide +kernel

end {ns}
"""


def capFee(base, p, x, h, i, mult):
    """`Stem.Layout.capFee` exactly: the layer fee with the label price at its cap 2^i - 1."""
    d = (base ** (mult * 2 ** (h - i - 1)) - 1) * (1 + x * (2 ** i - 1))
    return d / (1 + p * d)


def ceilFrac(f):
    return -((-f.numerator) // f.denominator)


def nodeTables(base, P, x, h, Q):
    """Least integer I, E with capFee(.., 2 or 1) / 2^(11+i-j) <= I/Q, E/Q (the hypotheses of capIE)."""
    p = Fraction(P, 1000)
    I = [[ceilFrac(capFee(base, p, x, h, i, 2) / 2 ** (11 + i - j) * Q) for i in range(h)] for j in range(11)]
    E = [[ceilFrac(capFee(base, p, x, h, i, 1) / 2 ** (11 + i - j) * Q) for i in range(h)] for j in range(11)]
    return I, E


def nodeLanes(P):
    """Fill I and E from `lanes`: one {"base": [num, den], "x": [num, den]} per lane, at price P."""
    I, E = [], []
    for lane in P.pop("lanes"):
        base = Fraction(*lane["base"])
        x = Fraction(*lane["x"])
        a, b = nodeTables(base, P["p"], x, P["h"], P["Q"])
        I.append(a)
        E.append(b)
    P["I"], P["E"] = I, E


if __name__ == "__main__":
    P = json.load(open(sys.argv[1]))
    gap = P.pop("gap")
    name = P.pop("name", "window")
    ns = P.pop("namespace", "Uniform2754.SideEval.Wide.Win.Generated")
    P.setdefault("base0", [0] * 11)
    P.setdefault("len", 1)
    if "lanes" in P:
        nodeLanes(P)
    A = Area(P)
    calibrate(A)
    sys.stdout.write(emit(A, gap, name, ns))

"""Least child tables on the 2,752 lower trees, from scratch, and their root fees.

Definitions transcribed from Alias29.SearchCost (lead-build excluded-src/Alias29SearchCost.lean:
up 25, pts 28, thin 35, dropP 41, lastG 44, headP 47, one 50, run 54, run1 58, run0 63, cheb 70,
cells 74, expd 84, full 89, prow 92, grid 95, lev 99), Uniform2752.Reuse (Line.bill
ReuseLines:183, fits/total/gap/below ReusePrefixFee:17-179) and Uniform2752FitsOffsets
(exInt 25, wsum 52, fitsK 79).

Node kinds as in Uniform2752.ChildRepair.Cert: tip (leaf), classic (modulus 2^b with
b in {0, 2, 3, 4}: lev cells), linear (any other modulus: lines from the upper hull of the
grid, one row per output index, overhead from fits/fitsK)."""
import os
import re
import sys
from pathlib import Path

sys.setrecursionlimit(100000)
S, W = 2**64, 2**32
ZN = 18446798701602677395
# Alias29SearchCost.lean is not on main (excluded corpus); point SEARCHCOST at a copy for tab2..tab4.
SEARCHCOST = Path(os.environ.get("SEARCHCOST", "excluded-src/Alias29SearchCost.lean"))


def up(a, b):
    return a*b//S + 1


def _tabs():
    src = SEARCHCOST.read_text()
    t = {}
    for b in (2, 3, 4):
        body = re.search(r"^def tab%d : List ℕ := \[(.*)\]$" % b, src, re.M)[1]
        t[b] = [int(x) for x in body.split(",")]
    return t


TAB = _tabs()


def prow(b):
    return TAB.get(b, [])[2:]


def ent(r, T):
    return r // (2**21)**T % 2**21


# ---- grid (key = Nat.mul) ------------------------------------------------------------------

def grid(z, C, A, B):
    """Points (p, g) for s = 2 .. 2C, as `pts Nat.mul z (B.tail.take C) 1 (up z z) A1 (A2..AC)`."""
    Bs = B[1:C+1]
    As = A[2:C+1]
    out = []
    j, x, a = 1, up(z, z), A[1]
    for idx, b in enumerate(Bs):
        out.append((j*j, up(up(x, a), b)))
        if idx >= len(As):
            break
        a2 = As[idx]
        x = up(x, z)
        out.append(((j+1)*j, up(up(x, a2), b)))
        x = up(x, z)
        j += 1
        a = a2
    return out


def thin(D, l, s=2, n=2):
    out = []
    for p, g in l:
        s1 = s+1
        if s == n:
            out.append((p, g))
            n = s1 + s//D
        s = s1
    return out


def dropP(X, l):
    i = 0
    while i < len(l) and l[i][0] <= X:
        i += 1
    return l[i:]


def cheb(X, c1, p):
    if p <= X:
        return W
    v = p*c1
    d = p-X
    return 1 + v*W//(v+d*d)


def run(u, gE, l, q, acc):
    for p, g in l:
        v = u(p)
        if v < q:
            acc += g*(q-v)
            q = v
    return acc + q*gE


def run1(u, gE, pc, cs, l, q, acc):
    for p, g in l:
        if p < pc:
            v = u(p)
            if v < q:
                acc += g*(q-v)
                q = v
        else:
            return run(u, gE, cs, q, acc)
    return run(u, gE, cs, q, acc)


def run0(u, gE, pc, T, cs, rs, l, q, acc):
    i = 0
    for r in rs:
        if i >= len(l):
            return run(u, gE, cs, q, acc)
        p, g = l[i]
        if p < pc:
            v = u(p)
            if v < q:
                acc += g*(q-v)
                q = v
            v = ent(r, T)*4096
            if v < q:
                acc += g*(q-v)
                q = v
            i += 1
        else:
            return run(u, gE, cs, q, acc)
    return run1(u, gE, pc, cs, l[i:], q, acc)


def cells_least(c, gE, D, M, rs, G, ncells):
    """Least `vs` passing `cells` for `ncells` cells (each value >= the previous one)."""
    vs = []
    T, pv, l, cs = 1, S, G, thin(48, G)
    for _ in range(ncells):
        X = (T-1)*c
        thr = X + (X//8 + (16*c + M))
        l2, cs2 = dropP(X, l), dropP(thr, cs)
        pc = cs2[0][0] if cs2 else S
        u = lambda p, X=X: cheb(X, c-1, p)
        if T <= 80:
            val = run0(u, gE, pc, T-1, cs2, rs, G, W, 0)
        else:
            val = run1(u, gE, pc, cs2, l2, W, 0)
        v = max(pv, -(-val // W))
        vs.append(v)
        T, pv, l, cs = T + (1 if T < D else T//D), v, l2, cs2
    return vs


def cells_check(c, gE, D, M, rs, G, vs):
    T, pv, l, cs = 1, S, G, thin(48, G)
    for v in vs:
        X = (T-1)*c
        thr = X + (X//8 + (16*c + M))
        l2, cs2 = dropP(X, l), dropP(thr, cs)
        pc = cs2[0][0] if cs2 else S
        u = lambda p, X=X: cheb(X, c-1, p)
        val = (run0(u, gE, pc, T-1, cs2, rs, G, W, 0) if T <= 80 else
               run1(u, gE, pc, cs2, l2, W, 0))
        if not (pv <= v and val <= v*W):
            return False
        T, pv, l, cs = T + (1 if T < D else T//D), v, l2, cs2
    return True


def expd(D, vs, T=1, k=1):
    out = []
    for v in vs:
        out.extend([v]*k)
        k = 1 if T < D else T//D
        T = T + k
    return out


def full(D, vs):
    return [S] + expd(D, vs)


def ncells_for(n, D=200):
    """Least number of cells whose `full D` table has more than n+1 entries... i.e. covers 0..n."""
    T, k, length, cnt = 1, 1, 1, 0
    while length <= n:
        length += k
        cnt += 1
        k = 1 if T < D else T//D
        T += k
    return cnt


MCONST = {4: 2026, 3: 901, 2: 401}


def lev_least(z, b, C, A, B, n):
    assert C < len(A) and C < len(B) and 0 < C
    G = grid(z, C, A, B)
    gE = G[-1][1]
    vs = cells_least(2**b, gE, 200, MCONST.get(b, 0), prow(b), G, ncells_for(n))
    return vs


def lev(z, b, C, A, B, vs):
    if not (C < len(A) and C < len(B) and 0 < C):
        return False
    G = grid(z, C, A, B)
    return cells_check(2**b, G[-1][1], 200, MCONST.get(b, 0), prow(b), G, vs)


# ---- linear nodes -----------------------------------------------------------------------------

def binom(n, k):
    r = 1
    for i in range(k):
        r = r*(n-i)//(i+1)
    return r


def below(m, n, k):
    return sum(binom(n, i)*(m-1)**(n-i) for i in range(k))


def exInt(m, n, j):
    r = n*m**n
    for i in range(1, j+1):
        r = r - m**(n+1) + m*below(m, n, i)
    return r


class Excess:
    """exInt m n j for all n <= C and j <= J, by the recurrence (memoised per m)."""
    def __init__(self, m, C, J):
        self.m, self.tab = m, {}
        for n in range(C+1):
            # below(m, n, i) for i = 0..J incrementally
            r = n*m**n
            row = [r]
            bl = 0
            for i in range(1, J+1):
                bl += binom(n, i-1)*(m-1)**(n-i+1) if i-1 <= n else 0
                r = r - m**(n+1) + m*bl
                row.append(r)
            self.tab[n] = row

    def __call__(self, n, j):
        return self.tab[n][j]


def wsum(ex, m, C, b, k):
    return sum(ex((s+1)//2, b + k(s+1)) * m**(C - (s+1)//2) for s in range(2*C))


def least_H(ex, m, C, b, k):
    """Least H with fitsK S m C b k H."""
    M = m**(C+1)
    lhs = S*(b-1)*M + S*wsum(ex, m, C, b, k)
    return max(0, -(-lhs // M))


def total(m, C, k):
    t = C*(C+1)*m**(C+1)
    n = C+1
    gap = n*m**n
    for i in range(1, k+1):
        gap = gap - m*(m**n - below(m, n, i))
        t = t - 2*m*gap
    return t


def least_d_fits(m, C, b):
    """Least d with fits S m C b d."""
    M = m*m**(C+1)
    lhs = b*S*M + S*total(m, C, b)
    return max(0, -(-lhs // M) - S)


def upper_hull(pts):
    """Upper hull of points sorted by p (strictly increasing p)."""
    h = []
    for p, g in pts:
        while len(h) >= 2:
            (p1, g1), (p2, g2) = h[-2], h[-1]
            # remove h[-1] if it lies on or below the segment h[-2] -> (p, g)
            if (g2-g1)*(p-p1) <= (g-g1)*(p2-p1):
                h.pop()
            else:
                break
        h.append((p, g))
    return h


def hull_lines(G):
    """Lines <intercept, slope, scale = 1> above every grid point, one per upper hull edge
    (slope rounded up), plus the flat line through the last point."""
    pts = sorted(set(G))
    # keep the max g per p
    best = {}
    for p, g in pts:
        best[p] = max(best.get(p, 0), g)
    pts = sorted(best.items())
    h = upper_hull(pts)
    lines = []
    for (p1, g1), (p2, g2) in zip(h, h[1:]):
        B = max(1, -(-(g2-g1)//(p2-p1)))
        A = max(g - B*p for p, g in G)
        if A < 0:
            continue
        lines.append((A, B, 1))
    if not lines:
        A = max(g for _, g in G)
        lines.append((A, 1, 1))
    # dedupe
    return sorted(set(lines), key=lambda x: -x[1])


def check_line(l, G, m=0, k=None):
    A, B, D = l
    if k is None:
        return all(g*D <= A + p*B for p, g in G)
    return all(g*D + B*m*k(s) <= A + p*B for s, (p, g) in enumerate(G, start=2))


def bill_amount(l, m, T, d):
    A, B, D = l
    return -(-(A*S + B*m*(T*S + d)) // (D*S))


def linear_table(m, C, n, A, B, z=ZN, offsets=False, ex=None):
    """Least table of a linear node: S :: [min over lines of the bill at T for T = 1..n]."""
    G = grid(z, C, A, B)
    lines = hull_lines(G)
    assert all(check_line(l, G) for l in lines)
    if ex is None:
        ex = Excess(m, C, 16+17)
    k0 = lambda s: 0
    # node base and overhead, no offsets: least over b of fits / fitsK
    cands = []
    for b in range(1, 17):
        cands.append((least_H(ex, m, C, b, k0), b, 'fitsK'))
        cands.append((least_d_fits(m, C, b), b, 'fits'))
    d0, b0, how = min(cands)
    info = {'lines': len(lines), 'base': b0, 'd': d0, 'how': how}
    ds = [d0]*len(lines)
    ks = None
    if offsets:
        # Common offset k(s) for all lines (Cert.linear): the least slack hint over the lines,
        # capped at 16, k(0) = k(1) = 0, shared by s = 2n, 2n+1 as in R3.
        hint = []
        for s, (p, g) in enumerate(G, start=2):
            hint.append(min(16, min((Ai + Bi*p - g*Di)//(Bi*m) for Ai, Bi, Di in lines)))
        kk = [0]*(2*C+2)
        for nn in range(1, C+1):
            vals = [hint[s-2] for s in (2*nn, 2*nn+1) if 2 <= s <= 2*C]
            v = min(vals)
            for s in (2*nn, 2*nn+1):
                if s <= 2*C+1:
                    kk[s] = v
        k = lambda s: kk[s] if s < len(kk) else 0
        assert all(check_line(l, G, m, k) for l in lines)
        cands = [(least_H(ex, m, C, b, k), b) for b in range(1, 17)]
        dK, bK = min(cands)
        info.update({'base_k': bK, 'd_k': dK, 'ks_nonzero': sum(1 for x in kk if x)})
        if dK < d0:
            ds = [dK]*len(lines)
            ks = kk
    if offsets == 'line':
        # Per-line offsets and overheads exactly as private Uniform2753R3Bills.py adjusted()
        # (lines 230-262): hint per grid point, offset per n the min of its two points, capped
        # at 16; overhead (b-1)S + 2 sum_n E_n[b+k_n] from the rounded-up tail/excess recurrence.
        costs = []
        q = [S]+[0]*32
        e = [0]*33
        for nn in range(1, C+1):
            for j in range(32, 0, -1):
                e[j] += -(-q[j]//m)
                q[j] += -(-(q[j-1]-q[j])//m)
            costs.append(e.copy())
        ds = []
        nz = 0
        for A_, B_, D_ in lines:
            hints = [min(16, (A_+p*B_-g*D_)//(B_*m)) for p, g in G]
            offs = [min(hints[i:i+2]) for i in range(0, len(hints), 2)]
            assert all(g*D_ <= A_+B_*(p-m*offs[j//2]) for j, (p, g) in enumerate(G))
            H = min((b-1)*S+2*sum(row[b+kk] for row, kk in zip(costs, offs)) for b in range(1, 17))
            ds.append(min(H, d0))
            nz += any(offs)
        info.update({'lines_with_offsets': nz, 'd_min': min(ds)})
    if isinstance(offsets, tuple) and offsets[0] == 'group':
        # Groups of consecutive hull lines share one offset function k (k(0) = k(1) = 0,
        # k(s) = least slack hint over the group's lines at grid index s, capped at 16), one
        # base b and one overhead H = least with fitsK S m C b k H (exact, as the kernel checks).
        ngroups = offsets[1]
        size = -(-len(lines)//ngroups)
        groups = [list(range(i, min(i+size, len(lines)))) for i in range(0, len(lines), size)]
        ds = [0]*len(lines)
        gdata = []
        for gl in groups:
            kk = [0, 0] + [min(16, min((lines[i][0]+p*lines[i][1]-g*lines[i][2])//(lines[i][1]*m)
                                       for i in gl)) for p, g in G] + [0]
            k = lambda s, kk=kk: kk[s] if s < len(kk) else 0
            assert all(check_line(lines[i], G, m, k) for i in gl)
            H, b = min((least_H(ex, m, C, b, k), b) for b in range(1, 17))
            if H >= d0:
                kk, H, b = [0]*len(kk), d0, b0
            for i in gl:
                ds[i] = H
            gdata.append((b, kk, H, gl))
        info['groups'] = gdata
    y = [S]
    used = set()
    for T in range(1, n+1):
        v, ix = min((bill_amount(l, m, T, d), i) for i, (l, d) in enumerate(zip(lines, ds)))
        used.add(ix)
        v = max(v, y[-1])
        assert v <= 2**96
        y.append(v)
    info['d_used'] = ds[0]
    info['used'] = len(used)
    return y, info


# ---- trees ----------------------------------------------------------------------------------

def tip(n, wt, z=ZN):
    """Least leaf table passing `tips` (ChildRepairTree): zn^((wt-1)t) S <= A_t S^((wt-1)t)."""
    e = wt-1
    return [S] + [-(-(z**(e*t)*S) // S**(e*t)) for t in range(1, n+1)]


def table(t, memo, log, offsets=False, z=ZN, wt=1):
    key = id(t)
    if key in memo:
        return memo[key]
    if t[0] == 'leaf':
        y = tip(t[1], wt, z)
        memo[key] = y
        return y
    m, C, n, a, b = t[1:]
    A = table(a, memo, log, offsets, z, wt)
    B = table(b, memo, log, offsets, z, wt)
    if m in (1, 4, 8, 16):
        bb = m.bit_length()-1
        vs = lev_least(z, bb, C, A, B, n)
        assert lev(z, bb, C, A, B, vs)
        y = full(200, vs)
        assert len(y) > n
        log.append(('classic', m, C, n, len(vs)))
    else:
        y, info = linear_table(m, C, n, A, B, z, offsets)
        log.append(('linear', m, C, n, info))
    memo[key] = y
    return y

#!/usr/bin/env python3
"""Untrusted estimate of the 25 rows of the three-grid `bound` at uniform caps.

Usage (from the repository root):
    python3 -I -B scripts/three_rows_estimate.py [--top N] [--md OUT.md]

Mirrors in exact rational arithmetic, from the Lean sources:
  - the shape sum `inner W i j k` (via scripts/three_rows.py),
  - `weight i k` (Load.commonPrice k (i+3) * 10^6, from the pooled bank),
  - `debit i k`, `tripleCell i j k`, `reserveTicks i`.
For uniform caps W the row is
    overrun(W) = sum over active (j,k) of max 0 (weight i k * (i+4)(i+3)(i+2) * W * S_jk - tripleCell i j k)
with S_jk = inner at W = 1, against the budget reserveTicks i / 2^32 + sum_k debit i k.
All quantities are in μG (the target of `three` is 1,870.230649).
Self-checks: `pruneBudget` (sum of debits ≤ 1.564343) and `tripleBudget`
(sum of tripleCap + 2 ≤ 1,870.230649). The shape sums at row 0 match the
kernel-checked literals of a three_rows.py build.
"""
import importlib.util, math, os, re, sys
from fractions import Fraction as F
from math import comb

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_spec = importlib.util.spec_from_file_location("three_rows", os.path.join(ROOT, "scripts", "three_rows.py"))
TR = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(TR)
TR.CAP = TR.load_caps()


def src(name):
    return open(os.path.join(ROOT, "src", name)).read()


def lean_list(text, defname):
    """The literal list of `def defname ... := ([a, b, ...] : List ℕ)[i.val]!`."""
    m = re.search(r"^def " + defname + r" [^\n]*:=\s*\(\[(.*?)\] : List ℕ\)", text, re.M | re.S)
    return [int(x, 0) for x in m.group(1).replace("\n", "").split(",")]


INV = src("Uniform2754ChainThreeInvoice.lean")
WORD = lean_list(INV, "tripleWord")
TICKS = lean_list(INV, "tripleTicks")
RESERVE = lean_list(INV, "reserveTicks")
assert len(WORD) == len(TICKS) == len(RESERVE) == 25

BANK = {}
for k, body in re.findall(r"if k = (\d) then \[(.*?)\]", src("Alias29Pooled.lean"), re.S):
    BANK[int(k)] = [int(x) for x in body.replace("\n", "").split(",")]
assert sorted(BANK) == [0, 1, 2]


def pooled(k, j):
    return BANK[k][j] if j < len(BANK[k]) else 0


DEEP = {0: 512, 1: 960, 2: 512, 3: 312}
NN = {0: 512, 1: 992, 2: 512, 3: 412}


def npos(t):
    if t == 0:
        return 2**18 * (DEEP[1] * DEEP[3])
    if t == 1:
        return 2**18 * (DEEP[1] * (NN[3] - DEEP[3]) + (NN[1] - DEEP[1]) * DEEP[3])
    return 2**18 * ((NN[1] - DEEP[1]) * (NN[3] - DEEP[3]))


def weight(i, k):
    # Load.commonPrice k (interiorLoad i) * 10^6, interiorLoad i = i + 3, common t (j+1)
    return F(npos(k)) * F(pooled(k, i + 4), 2**200) * 10**6


Q2 = 2**62 // 255**6
BASE = 39 * 135 * 255**3
ACC = F(2**81 * BASE * 255**12 * (Q2 * 4002), 2**256)
SCALE = ACC * 2**127
Z1 = 5 * DEEP[1] + 6 * (NN[1] - DEEP[1])
Z3 = 5 * DEEP[3] + 6 * (NN[3] - DEEP[3])
Z = 2**18 * Z1 * Z3
ZM = TR.monus(Z, 36 * 614407 + 512 * 36 * 82 + 512 * Z1 * 6 * 2)
SLOTS = [F(745, 29), F(820, 29), F(828, 29)]


def unit_cap(t):
    return SCALE * (SLOTS[t] / ZM)


def tests(q):
    incoming = 54 * comb(q + 4, 4)
    partial = 54 * sum(comb(s + 2, 2) * (s + 2) * comb(q - s + 2, 2) for s in range(TR.monus(q, 2)))
    return 17 * incoming + 416 * partial


def debit(i, k):
    return weight(i, k) * unit_cap(k) * tests(i + 4) / 10**48


def read_interior(word, j, k):
    return (word >> (48 * (3 * (j - 1) + k))) % 2**48 if 1 <= j <= 27 else 0


def triple_cell(i, j, k):
    return F(read_interior(WORD[i], j, k), 2**32)


def shape_sum(n, j, k):
    """inner at W = 1: sum over s and shapes of mult * cost * [eligible]."""
    tot = F(0)
    for s in range(3):
        for q in TR.SHAPES:
            if TR.eligible_s(n, j, s, k, q):
                tot += TR.mult(n, q) * TR.cost_s(n, j, s, k, q)
    return tot


def self_check():
    tot = sum(debit(i, k) for i in range(25) for k in range(3))
    assert tot <= F(1564343, 10**6), float(tot)
    for i in range(25):
        assert sum(read_interior(WORD[i], j, k) for j in range(44) for k in range(3)) == TICKS[i], i
    cap = sum(F(TICKS[i] + RESERVE[i], 2**32) for i in range(25))
    assert cap + 2 <= F(1870230649, 10**6), float(cap)
    return float(tot), float(cap)


def row(i):
    n = i + 4
    desc = n * (n - 1) * (n - 2)
    cells = []
    for j in range(44):
        for k in range(3):
            if TR.active(j, k):
                a = weight(i, k) * desc * shape_sum(n, j, k)   # overrun = max 0 (a W - c)
                c = triple_cell(i, j, k)
                cells.append((j, k, a, c))
    budget = F(RESERVE[i], 2**32) + sum(debit(i, k) for k in range(3))
    return cells, budget


def overrun(cells, W):
    return sum(max(F(0), a * W - c) for (_, _, a, c) in cells)


def largest_uniform(cells, budget):
    """Largest W >= 0 with overrun(W) <= budget (overrun is piecewise linear, nondecreasing)."""
    pts = sorted({c / a for (_, _, a, c) in cells if a > 0})
    lo = F(0)
    for p in pts + [None]:
        # on [lo, p] the active set is {c/a < W} = cells with c/a <= lo
        act = [(a, c) for (_, _, a, c) in cells if a > 0 and c / a <= lo]
        A = sum(a for a, _ in act)
        C = sum(c for _, c in act)
        if A == 0:
            if p is None:
                return None          # never binding
            lo = p
            continue
        W = (budget + C) / A          # solves A W - C = budget on this piece
        if p is None or W <= p:
            return max(W, lo)
        lo = p
    return None


def main(argv):
    top = int(argv[argv.index("--top") + 1]) if "--top" in argv else 3
    md = argv[argv.index("--md") + 1] if "--md" in argv else None
    dsum, cap = self_check()
    lines = []
    out = lines.append
    out("| row i | n | active cells | budget μG | overrun at W=1 μG | ratio | largest uniform W | log2 W | top cells at W=1 (j,k: share) |")
    out("|---|---|---|---|---|---|---|---|---|")
    detail = []
    for i in range(25):
        cells, budget = row(i)
        o1 = overrun(cells, F(1))
        Wmax = largest_uniform(cells, budget)
        contrib = sorted(((max(F(0), a - c), j, k) for (j, k, a, c) in cells), reverse=True)
        tops = ", ".join(f"{j},{k}: {float(v / o1) * 100:.0f}%" for (v, j, k) in contrib[:top] if o1 > 0)
        out(f"| {i} | {i + 4} | {len(cells)} | {float(budget):.6f} | {float(o1):.6g} | "
            f"{float(o1 / budget):.4g} | {float(Wmax):.6g} | "
            f"{math.log2(Wmax.numerator) - math.log2(Wmax.denominator):.2f} | {tops} |")
        if Wmax is not None:
            assert overrun(cells, Wmax) <= budget
        detail.append((i, Wmax))
    text = "\n".join(lines)
    print(f"self-check: sum of debits {dsum:.6f} μG (pruneBudget 1.564343); "
          f"sum of tripleCap {cap:.6f} μG (+2 ≤ 1,870.230649)")
    print(text)
    if md:
        open(md, "w").write(text + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])

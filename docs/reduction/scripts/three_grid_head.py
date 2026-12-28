"""Stage-one cut, marker and guard relaxation for ThreeGridCapLemma.md.

Run python3 -I -B docs/reduction/scripts/three_grid_head.py at the repository root.
"""
import importlib.util
import math
from fractions import Fraction
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location("rows", ROOT / "scripts/three_rows_estimate.py")
rows = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rows)
shapes = rows.TR


@cache
def site(k, t):
    count = (16 << k) << t
    return Fraction((count + 2048) // 2049, count)


@cache
def marked(j, k, s):
    generations = (int(s != 0), 1, shapes.near(s))
    return math.prod(site(k, j + 1 + h) for h in generations)


def guard(n, j):
    # Expose paths through site j+9. A GuardS hit has one of two final sites.
    tails = 1 << (46 - (j + 9))
    return min(1, 2 * (n + 1) * Fraction((tails + 2048) // 2049, tails))


def subtotal(i, j, k):
    n = i + 4
    total = 0
    for s in range(3):
        for e, extra in shapes.SHAPES:
            q = e, extra
            if shapes.eligible_s(n, j, s, k, q):
                # cost_s cancels the prescribed head and one independent turn.
                m = site(k, j + e + 1 + extra[0]) if extra is not None else 1
                total += shapes.mult(n, q) * shapes.fraction_s(n, j, q) * marked(j, k, s) * m
    return total * guard(n, j) * rows.unit_cap(k) * rows.weight(i, k) * n * (n - 1) * (n - 2)


def main():
    rows.self_check()
    for i in range(25):
        cells = [(j, k, subtotal(i, j, k), rows.triple_cell(i, j, k))
                 for j in range(44) for k in range(3) if shapes.active(j, k)]
        budget = Fraction(rows.RESERVE[i], 2**32) + sum(rows.debit(i, k) for k in range(3))
        scale = rows.largest_uniform(cells, budget)
        assert 0 < scale < 1 and rows.overrun(cells, scale) == budget
        # Rounding is for display only.
        print(i, f"{-math.log2(scale):.2f}", max(cells, key=lambda c: c[2]*scale-c[3])[:2])


if __name__ == "__main__":
    main()

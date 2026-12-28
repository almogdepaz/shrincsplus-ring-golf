#!/usr/bin/env python3
"""Per-cell cap levels implied by the booked three-grid cells (untrusted estimate).

Usage (from the repository root):
    python3 -I -B scripts/three_rows_booked.py [--md OUT.md]

For row i and active cell (j, k), the booked cell tripleCell i j k is met by a cap that is
uniform within the cell at the level
    level_jk = tripleCell i j k / (weight i k * n(n-1)(n-2) * S_jk),
with S_jk the shape sum at caps 1 (scripts/three_rows_estimate.py). The cap of `byAverage`
bounds the head-bit average of gridSum, which carries the factor Load.unitCap k (about 2^73.7);
level_jk / unitCap k is then the probability scale P[Holds and suffix] that the booking implies.
"""
import importlib.util, math, os, sys
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_spec = importlib.util.spec_from_file_location("est", os.path.join(ROOT, "scripts", "three_rows_estimate.py"))
E = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(E)


def l2(x):
    x = F(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


def main(argv):
    md = argv[argv.index("--md") + 1] if "--md" in argv else None
    lines = ["| row i | uniform log2 W | tightest cell (j,k): log2 level | loosest cell: log2 level | "
             "spread (octaves) | log2 P implied, tightest | log2 P implied, loosest |",
             "|---|---|---|---|---|---|---|"]
    for i in range(25):
        cells, budget = E.row(i)
        W = E.largest_uniform(cells, budget)
        lv = sorted((c / a, j, k) for (j, k, a, c) in cells if a > 0 and c > 0)
        lo, hi = lv[0], lv[-1]
        lines.append(f"| {i} | {l2(W):.2f} | ({lo[1]},{lo[2]}): {l2(lo[0]):.2f} | ({hi[1]},{hi[2]}): {l2(hi[0]):.2f} | "
                     f"{l2(hi[0]) - l2(lo[0]):.1f} | {l2(lo[0]) - l2(E.unit_cap(lo[2])):.1f} | "
                     f"{l2(hi[0]) - l2(E.unit_cap(hi[2])):.1f} |")
    text = "\n".join(lines)
    print("log2 unitCap:", ", ".join(f"{l2(E.unit_cap(k)):.2f}" for k in range(3)))
    print(text)
    if md:
        open(md, "w").write(text + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])

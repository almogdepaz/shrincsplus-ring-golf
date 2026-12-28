"""Integer bounds for the raw owner continuation and its averaged replacement."""

import ast
import re
from fractions import Fraction as Q
from pathlib import Path

SRC = Path(__file__).resolve().parents[3] / "src"


def main():
    sheet = (SRC / "Uniform2752StrictSheet.lean").read_text()
    bridge = (SRC / "Uniform2752BridgeStrict.lean").read_text()
    alt = (SRC / "Alt131.lean").read_text()
    loaded = (SRC / "SignLoadedVisits.lean").read_text()
    rows, levels = (ast.literal_eval(re.search(rf"^  {key} := (\[.*\])$", sheet, re.M)[1])
                    for key in ("ws", "U"))
    assert len(rows) == 16 and len(levels) == 27

    def seq(text, key):
        line, = [line for line in text.splitlines() if line.strip().startswith(key+" ")]
        nums = list(map(int, re.findall(r"=> (\d+)", line)))
        assert len(nums) == 4
        return nums

    q, sr, bits = seq(bridge, "Q"), seq(bridge, "SR"), seq(alt, "def B")
    B = int(re.search(r"def BUDGET_SIGN : Nat := (\d+)", alt)[1])
    z = []
    for n, b, c, d, e in rows:
        assert d > 0 and 16*n*d <= (b*d+c)*B and (10**12)**d << c <= e**d
        z.append(Q(e << b, 10**12))
    side = z[12:15] + [Q(1)]
    rate = [Q(1, 2**b) + Q(v, 10**7)**14 for b, v in zip(bits, q)]
    u = [Q(y, 10**6) for y in levels]

    def upper(y):
        s = z[7]
        for i in (3, 2, 1):
            s = Q(sr[i], 10**10)*z[3+i]*s + side[i]*z[8+i]*rate[i]*y
        return s

    assert min(u[1:26]) > 20000 and max(u) < 23000 and u[26] == 1
    assert 0 < upper(0) <= upper(23000) < 1178
    print("upper at 0 and 23000", float(upper(0)), float(upper(23000)))
    cap = max(r[0] for r in rows[1:4]) + rows[8][0] + rows[12][0]
    assert cap == 1658406
    leaves = sum(map(int, re.findall(r"LowerLeaf.All.blocks \.ht[012] = (\d+)", loaded)))
    assert leaves == 2058505 and leaves > cap
    assert "5375270 + seek .ht2 + seek .ht1 + seek .ht0" in loaded
    assert leaves + 3316765 == 5375270
    assert 16*(5375270-cap) > 15*B and 23000 < 2**15
    # Compare the same four affine stage bounds under two compositions.
    def stage(i, s, v, width_row):
        build = z[3+i] if i else z[width_row]
        fail = rate[i]*side[i]*z[8+i]*v
        return Q(sr[i], 10**10)*build*s + (fail if i else build*fail)

    for row in (1, 2, 3):
        v = u[1]
        charged = stage(0, upper(v), v, row)
        reverse = z[7]
        for i in range(4):
            reverse = stage(i, reverse, v, row)
        assert reverse > charged
        print("width", 8 << row, "owner first", float(charged), "owner last", float(reverse))
    print("cap", cap, "lower leaf blocks", leaves, "coarse charge less scan", 5375270)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()

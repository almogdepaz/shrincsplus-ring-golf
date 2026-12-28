"""Generate load-18 block-5 fine rows for a kernel timing experiment."""

from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_shared import S, replay, solve


def pack(xs, bits):
    assert all(0 <= x < 1 << bits for x in xs)
    return sum(x << (bits * j) for j, x in enumerate(xs))


def sample(deck, count):
    n, b, u = 18, 5, 16
    rows, q, pool = {}, {}, {}

    def visit(block, kind, key, value):
        if block == b and kind == 0:
            rows[key] = value
        if block == b + 1:
            (pool if kind else q)[key] = value

    list(solve(n, deck, [0] * 11, visit))
    rates = deck[S.index(u, b)]
    old, den = S.grid(u, b)
    word = 16 * rates.radix
    scale = den**n * 4 * word ** (n + 1)
    unit = 1 << (38 * n - 151)

    def factor(h, d):
        return den ** (n - d) * word ** (n - h - d)

    prefix = ["import LateDirectTiming", "open LateDirectTiming",
              "namespace LateDirectSample", "set_option maxRecDepth 12000",
              "set_option maxHeartbeats 20000000"]
    banks, tests = {}, []
    keys = sorted(rows)
    for r in range(count):
        key = keys[len(keys) * (2 * r + 1) // (2 * count)]
        i, age, h, x, y, z, t = key
        pairs = S.I.bands(den // 2048, old, n - h - x, age, y, z, t)
        tail = sum(
            w * factor(h, d) * sum(v * pool[o, s] for o, s, v in rates.pool.get((i, h, d), ()))
            for d, w in enumerate(S.I.pooled(den // 2048, old, n - h, n - h))
            if h + d > 10
        )
        terms = []
        raw = tail
        for d, weights in enumerate(S.I.triangle(pairs, 10 - h)):
            a = h + d
            p, yy, zz, tag = S.carry(n, b, age, x, y, z, t, a)
            lanes = [(o, s, j) for o in range(2) for s in range(a + 1) for j in (0, 2)]
            values = [q.get((o, p, s, a - s, yy, zz, tag + j), 0) for o, s, j in lanes]
            columns = []
            for e, w in enumerate(weights):
                entries = rates.fine.get((i, h, e, d - e), ())
                coeff = {}
                for o, s, j, v in entries:
                    coeff[o, s, j] = coeff.get((o, s, j), 0) + v
                col = [coeff.get(lane, 0) for lane in lanes]
                assert sum(col) == sum(coeff.values())
                assert max(values) * sum(col) < 1 << 512
                raw += factor(h, d) * w * sum(v * c for v, c in zip(values, col, strict=True))
                columns.append(pack(col[::-1], 512))
            name = f"bank{i}_{h}_{d}"
            banks[name] = f"def {name} : List Nat := [" + ",".join(map(hex, columns)) + "]"
            terms.append(f"⟨{hex(pack(values, 512))},{len(lanes)-1},{hex(pack(weights, 128))},"
                         f"{name},{hex(factor(h, d))}⟩")
        assert ((raw * unit + scale - 1) // scale + 12 + unit - 1) // unit + 1 == rows[key]
        tests.append(f"check {hex(scale)} {hex(unit)} {hex(tail)} {hex(rows[key])} ["
                     + ",".join(terms) + "]")
    assert 0 < count <= len(rows)
    return "\n".join(prefix + list(banks.values()) + [
        "theorem checked : ([" + ",\n".join(tests) + "] : List Bool).all id = true := by",
        "  decide +kernel", "end LateDirectSample", ""])


if __name__ == "__main__":
    path = Path(sys.argv[1]) / "LateDirectSample.lean"
    data = sample(replay.R.generate(verify=True), int(sys.argv[2])).encode()
    path.write_bytes(data)
    print(sha256(data).hexdigest(), path.name)

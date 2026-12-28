"""Load-18 timing probe with actual block-two checkpoint and two contracted steps."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_shared import S, replay, solve, quantize
from late_direct_timing import pack


def transfer(n, u, b, deck, initial):
    rates = deck[S.index(u, b)]
    old, den = S.grid(u, b)
    word = 16 * rates.radix
    scale = den**n * 4 * word ** (n + 1)
    out = Counter()
    for (kind, state), mass in initial.items():
        if not mass:
            continue
        if kind:
            i, h = state
        else:
            i, age, h, x, y, z, t = state
            pairs = S.I.bands(den // 2048, old, n - h - x, age, y, z, t)
            for d, row in enumerate(S.I.triangle(pairs, 10 - h if b else 0)):
                a = h + d
                p, yy, zz, tag = S.carry(n, b, age, x, y, z, t, a)
                for e, w in enumerate(row):
                    if not w:
                        continue
                    fac = mass * den ** (n - d) * word ** (n - a) * w
                    for o, s, flag, v in rates.fine.get((i, h, e, d - e), ()):
                        dest = (1, (o, s)) if s > 10 else (0, (o, p, s, a - s, yy, zz, tag + flag))
                        out[dest] += v * fac
        if b:
            for d, w in enumerate(S.I.pooled(den // 2048, old, n - h, n - h)):
                if kind or h + d > 10:
                    fac = mass * den ** (n - d) * word ** (n - h - d) * w
                    for o, s, v in rates.pool.get((i, h, d), ()):
                        out[1, (o, s)] += v * fac
    return out, scale


def generate(deck):
    n = 18
    unit = 1 << (38 * n - 151)
    _, targets, _ = replay.costs()
    vals = {}

    def visit(b, kind, state, value):
        if b == 2:
            vals[kind, state] = value

    upper = {u: v for bits, u, v in solve(n, deck, [0]*11, visit) if bits == 7}
    keys = sorted(vals)
    assert len(keys) == 1312
    codes = []
    for key in keys:
        z = vals[key]
        s = max(0, (z-1).bit_length() - 7)
        codes.append(64*s + ((z-1) >> s) + 1)
    checkpoint = pack(codes, 14)
    text = ['''import Init
namespace LateDirectOpening
set_option maxRecDepth 12000
set_option maxHeartbeats 100000000
def value (c : Nat) : Nat :=
  if c < 128 then c else (64 + c % 64) <<< (c / 64 - 1)

def dot (p : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => a * value (p % 16384) + dot (p >>> 14) rest
''', f'def checkpoint : Nat := {hex(checkpoint)}']
    for u in (16, 32, 64):
        initial = {(0, (0, 3, h, 0, 0, 0, 0)): comb(n,h)*(u-1)**(n-h) for h in range(n+1)}
        first, d0 = transfer(n, u, 0, deck, initial)
        second, d1 = transfer(n, u, 1, deck, first)
        assert set(second) <= set(keys)
        mul = d0 * d1
        const = (2*unit + 12)*(sum(initial.values()) * mul + sum(first.values())*d1)
        rhs = targets[u, n] * mul
        actual = sum(second[key] * quantize(vals[key], 7) for key in keys) * unit + const
        assert upper[u] * mul <= actual <= rhs
        text.append(f'def weights{u} : List Nat := [' + ',\n'.join(hex(second[k]) for k in keys) + ']')
        text.append(f'theorem checked{u} : dot checkpoint weights{u} * {hex(unit)} + {hex(const)} ≤ {hex(rhs)} := by decide +kernel')
    return '\n'.join(text + ['end LateDirectOpening', ''])


if __name__ == '__main__':
    output = Path(sys.argv[1]) / 'LateDirectOpening.lean'
    data = generate(replay.R.generate(verify=True)).encode()
    output.write_bytes(data)
    print(sha256(data).hexdigest(), output.name)

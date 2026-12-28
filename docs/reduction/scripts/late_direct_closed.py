"""O3. Check the finite matrix envelope via packed page supersolutions."""

import sys
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import ceil, comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLate as replay

S = replay.S


def encode(z):
    """Round up in units of L. Use the leading one implicitly."""
    shift = max(0, (z - 1).bit_length() - 8)
    m = ((z - 1) >> shift) + 1
    code = 128 * shift + m
    assert 1 <= code < 65536
    return code


def decode(code):
    if code < 256:
        return code
    return (128 + code % 128) << (code // 128 - 1)


def pages(n, deck, counts):
    unit = 1 << (38 * n - 151)

    def step(u, b, following):
        def wrap(row):
            @cache
            def entry(*state):
                raw = row(*state)
                assert raw % unit == 0
                # One extra unit pays for replacing ceiling by an affine bound.
                z = raw // unit + 1
                code = encode(z)
                value = decode(code)
                assert z <= value and 128 * value <= 129 * z
                counts[0] += 1
                counts[1] = max(counts[1], code)
                return unit * value

            return entry

        return tuple(wrap(f) for f in S.advance(n, u, b, deck, following))

    shared = None
    for b in range(10, 4, -1):
        shared = step(16, b, shared)
    for u in (16, 32, 64):
        page = shared
        for b in range(4, -1, -1):
            page = step(u, b, page)
        yield u, sum(
            comb(n, h) * (u - 1) ** (n - h) * page[0](0, 3, h, 0, 0, 0, 0)
            for h in range(n + 1)
        )


def main():
    _, targets, units = replay.costs()
    deck = replay.R.generate(verify=True)
    counts = [0, 0]
    margins = {}
    digest = sha256()
    ticks = 0
    print("k i exact/target envelope/target slack_ticks (exact fractions)")
    for n in replay.LOADS:
        exact = dict(S.solve(n, deck))
        for k, (u, upper) in enumerate(pages(n, deck, counts)):
            v = exact[u]
            digest.update(f"{n} {u} {v}\n".encode())
            target = targets[u, n]
            rate = units[u, n]
            assert rate > 0 and 0 < v <= upper
            assert 20 * v <= 19 * target
            margins[k, n - 1] = Fraction(target - upper, target)
            ticks += ceil(rate * upper)
            print(k, n - 1, Fraction(v, target), Fraction(upper, target),
                  rate * (target - upper), flush=True)
    assert digest.hexdigest() == "e9ae14b40391ad5d58c7a6eed0f6b7e54626c0551be2aa876c59b835ba2053b5"
    print("Entries, max code, hex digits", *counts, 4 * counts[0])
    print("High ticks", ticks)
    for k in range(3):
        m, i = min((margins[k, i], i) for i in range(6, 28))
        print("Width index", k, "minimum slack ppm (floor)", 10**6 * m // 1, "at i", i)
    assert len(margins) == 66 and min(margins.values()) > 0


if __name__ == "__main__":
    main()

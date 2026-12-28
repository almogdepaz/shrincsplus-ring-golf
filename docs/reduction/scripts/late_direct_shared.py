"""O3 size estimates. Share blocks 2 through 10 and compute the pages locally."""

from fractions import Fraction
from functools import cache
from math import ceil, comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_closed import S, replay


def quantize(z, bits):
    """A code with eight exponent bits and bits-1 trailing significand bits."""
    shift = max(0, (z - 1).bit_length() - bits)
    m = 1 + ((z - 1) >> shift)
    half = 1 << (bits - 1)
    code = shift * half + m
    assert 0 < code < 256 * half
    value = code if code < 2 * half else (half + code % half) << (code // half - 1)
    assert value == m << shift and z <= value
    return value


def solve(n, deck, counts, visit=None):
    unit = 1 << (38 * n - 151)

    def step(u, b, following):
        def wrap(kind, row):
            @cache
            def entry(*state):
                counts[b] += 1
                raw = row(*state)
                assert raw % unit == 0
                if visit is not None:
                    visit(b, kind, state, raw // unit + 1)
                return raw + unit
            return entry
        return tuple(wrap(j, f) for j, f in enumerate(S.advance(n, u, b, deck, following)))

    common = None
    for b in range(10, 1, -1):
        common = step(16, b, common)

    def rounded(row, bits):
        @cache
        def entry(*state):
            return unit * quantize(row(*state) // unit, bits)
        return entry

    for bits in (0, 8, 7, 6, 5, 4):
        counts[0] = counts[1] = 0
        cut = tuple(rounded(row, bits) for row in common) if bits else common
        for u in (16, 32, 64):
            root = step(u, 0, step(u, 1, cut))[0]
            upper = sum(
                comb(n, h) * (u - 1) ** (n - h) * root(0, 3, h, 0, 0, 0, 0)
                for h in range(n + 1)
            )
            yield bits, u, upper


def main():
    _, targets, units = replay.costs()
    deck = replay.R.generate(verify=True)
    totals = [0] * 11
    results = {}
    for n in replay.LOADS:
        counts = [0] * 11
        for bits, u, upper in solve(n, deck, counts):
            ratio = Fraction(upper, targets[u, n])
            results.setdefault(bits, {})[u, n] = (ratio, ceil(units[u, n] * upper))
        totals = [x + y for x, y in zip(totals, counts, strict=True)]
        print("Load", n, "rows by block", *counts, flush=True)
    print("Rows", sum(totals), "by block", *totals)
    for bits, cells in results.items():
        assert len(cells) == 66
        ratio, worst = max((q, key) for key, (q, _) in cells.items())
        failed = [key for key, (q, _) in cells.items() if q >= 1]
        digits = (totals[2] * (bits + 7) + 3) // 4 if bits else 0
        print("bits", bits, "hex digits", digits, "ticks", sum(t for _, t in cells.values()),
              "worst", worst, "slack ppm", (1 - ratio) * 10**6 // 1, "failed", failed)
        if not bits:
            assert not failed


if __name__ == "__main__":
    main()

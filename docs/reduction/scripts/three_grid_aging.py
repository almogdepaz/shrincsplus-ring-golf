"""Directed row-10 comparison with extra cold keys and age-dependent lanes."""
from collections import Counter
from functools import cache
from math import factorial, floor
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location('comparison', Path(__file__).with_name('three_grid_return.py'))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
R = D.R


@cache
def paint(h, w, r, n, g, allow_a):
    counts = Counter({(0, 0, 0): 1})
    # Coordinates A,B,C. The rate for w and r already includes 1/1536.
    for number, poly in [(h, (0, 1, 1)), (w, (3 if allow_a else 0, 3, 1)),
                         (r, (3, 1, 1)), (n, (1, 1, 1)), (g, (0, 0, 1))]:
        for _ in range(number):
            old, counts = counts, Counter()
            for z, v in old.items():
                for i, x in enumerate(poly):
                    if x:
                        t = list(z)
                        t[i] += 1
                        counts[tuple(t)] += v * x
    return {(a, b, c): v * factorial(a) * factorial(b) * factorial(c)
            for (a, b, c), v in counts.items()}


def head(base, shape, allow_a):
    out = Counter()
    for (k, h, w, r, n), x in base.items():
        for g, v in R.roles(shape, 0).items():
            if k + h + w + r + n + g <= 10:
                for z, y in paint(h, w, r, n, g, allow_a).items():
                    out[k, *z, 0] += x * v * y
    return out


def compare(worker, entries):
    full = R.prefix(27, 0, entries=entries, ages='all')
    omit = R.prefix(27, 0, entries=entries, ages='omit4')
    total = 0
    for shape in range(3):
        base = head(full, shape, False)
        extra = head(omit, shape, True)
        extra.subtract(head(omit, shape, False))
        assert min(extra.values()) >= 0
        total += R.forward(worker, 28, base + extra)
    return total


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe, fw = str(Path(tmp) / 'words'), str(Path(tmp) / 'forward')
        D.P.M.compile_words(exe)
        R.compile_forward(fw)
        R.check(fw)
        with D.P.M.processor(exe) as R.H.worker, D.P.M.processor(fw) as worker:
            R.init(worker, 10)
            for rate in (None, 1, 2):
                entries = R.delayed if rate is None else D.entries(True, rate, rate)
                ans = compare(worker, entries)
                print(rate, floor(ans * 2**32), float(ans), flush=True)

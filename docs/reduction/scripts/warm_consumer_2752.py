"""Reproduce the all-mask extension of the selected warm component."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import warm_all_2752 as ledger
import warm_all_fee_2752 as fees
import warm_book_2752 as book
import warm_masks_2752 as masks
import warm_pool_2752 as pool
import warm_quotes_2752 as quotes
import warm_weights_2752 as weights


def compare(name, source):
    path = HERE.parents[2] / "src" / f"Warm{name}2752.lean"
    assert path.read_bytes() == source.encode(), path.name
    print(path.name, "matched", path.stat().st_size, "bytes", flush=True)


def rear_key(v, n):
    # AnyGenerated.rearKey at q=28, s=4, including bands unused by shared.
    if v not in (4, 8):
        return 0, sum((v >> i) & 1 for i in range(4))
    h = n % 12
    band = h if h <= 5 else 6 if h == 10 else 7
    special = sum((band >> i) & 1 for i in range(3)) + ((v >> 3) & 1)
    return (1 if h <= 5 or h in (10, 11) else h + 2), special


def eligible():
    groups = pool.groups()
    candidates = [(v, n) for v in range(16) for n in range(12)
                  if v in (4, 8) or n == 0]
    count = 0
    for j in range(10):
        for b in range(16):
            live = j + b
            cap = live if live <= 5 else min(28, 10 if live <= 10 else live)
            for v in range(16):
                target = rear_key(v, min(11, cap) if v in (4, 8) else 0)
                members = [x for x in candidates if rear_key(*x) == target]
                assert members == groups[pool.key(v, live)], (v, j, b)
                count += 1
    print(count, "rear selections matched")


def maxima(data):
    source = (HERE.parents[2] / "src" / "WarmPool2752.lean").read_text()

    def parse(label):
        body = source.split(f"def {label} :")[1].split("| _, _")[0]
        rows = re.findall(r"\| (true|false), (\d+) => (0x[0-9a-f]+)", body)
        assert len(rows) == 20
        return {(flag == "true", int(k)): int(w, 16) for flag, k, w in rows}

    words, tags = parse("word"), parse("tags")
    count = comparisons = 0
    for pad, big, width, degree in [(104, False, 640, 12), (194, True, 1024, 19)]:
        for k, group in enumerate(pool.groups()):
            w, t = words[big, k], tags[big, k]
            for e in range(4, degree + 1):
                for i in range(e + 1):
                    w, y = divmod(w, 1 << width)
                    t, a = divmod(t, 8)
                    values = [data[pad][f"{v},{n}"][e][i] for v, n in group]
                    assert values[a] == max(values) == y, (big, k, e, i)
                    count += 1
                    comparisons += len(values)
            assert w == t == 0
    print(count, "attained maxima across", comparisons, "candidates")


def check():
    eligible()
    compare("Book", book.generate())
    compare("Masks", masks.generate(*masks.hist()))
    words = quotes.compute()
    for j in range(10):
        compare(f"QuoteJ{j}At", quotes.module(words, j)[1])
    data = {p: pool.pool(p) for p in (104, 194)}
    compare("Pool", pool.generate(data))
    maxima(data)
    compare("AllFee", fees.generate(fees.front()))
    compare("Weights", weights.generate(weights.matrix()))
    compare("All", ledger.generate(ledger.coefficients()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()

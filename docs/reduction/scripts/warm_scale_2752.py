"""Count selected row components and model the shared high-load calculation."""
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"


def counts(lo):
    cash = parts = 0
    for q in range(lo, 29):
        for k in range(q + 1):
            cash += 15
            parts += 15 * (k + 1)
    return cash, parts


def main():
    owners = [[m for m in range(1, 16) if (m & -m) == 1 << d] for d in range(4)]
    assert list(map(len, owners)) == [8, 4, 2, 1]
    for lo in (28, 12, 9, 3):
        print(lo, "through 28, cash and components", *counts(lo))
    cash, count = counts(12)
    assert (cash, count) == (5355, 61965)
    print("replicated GiB and user h", count * 7582186 / 2**30, count * 104.31 / 3600)

    files = sorted(SRC.glob("WarmLaneK*At2752.lean"))
    assert len(files) == 29
    body = "".join(p.read_text() for p in files)
    literals = re.findall("0x[0-9a-f]+", body)
    assert len(literals) == 614
    fixed = len(body.encode()) - sum(map(len, literals))
    kernel = (SRC / "WarmLaneKernel2752.lean").stat().st_size
    print("skeleton with kernel and 36-byte bounds", fixed + kernel + len(literals) * 36)
    print("hex dual field bytes", 104496100 * 44)

    large = sum(16 * (j+b+1) * (b+1) for j in range(29) for b in range(min(25, 28-j)+1))
    sample = sum(16 * (j+b+1) * (b+1) for j in range(10) for b in range(16))
    print("amount positions", large, sample)
    base = 0.358 + (17 * (140.90+16.42) + large/sample * 104.31) / 3600
    print("proxy hours before residual work", base)
    for us in (25, 50, 100, 200, 500):
        print(us, "microseconds per output slot, total hours", base + us * 104496100 / 3.6e9)
    print("residual microseconds at 4 and 10 hours",
          *((h-base)*3.6e9/104496100 for h in (4, 10)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()

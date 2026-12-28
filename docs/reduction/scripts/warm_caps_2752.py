"""Cross-check the last-invoice identity against the menu guide."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuGuide as guide


def check():
    starts = rear = changes = 0
    for q in range(3, 29):
        for slot in range(4):
            for width in (512, 256):
                base = width - guide.window(q, 7-slot, width) - 2*q
                roots = [max(0, base-k*((2 << slot)-2)) for k in range(q+1)]
                assert 512 >= roots[0] and roots == sorted(roots, reverse=True)
                starts += len(roots)
        for t in range(30, 37):
            values = [guide.invoice(q, t, k) for k in range(q+1)]
            for k in range(q+1):
                direct = min(values[:k+1])
                short = min(values[j] for j in (k, min(k, 5), min(k, 10)))
                assert 0 <= direct == short <= 512
                rear += 1
                changes += short != values[k]
    assert changes == 0
    print(starts, "starts,", rear, "invoice prefixes,", changes, "earlier minima")


if __name__ == "__main__":
    check()

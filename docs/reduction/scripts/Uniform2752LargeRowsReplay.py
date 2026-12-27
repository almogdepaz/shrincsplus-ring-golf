"""Replay of the hm and hf rows of large_note (src/Uniform2752LargeCut.lean).

hm is the section 2 rows j = 26..35 on A, and hf the section 4 rows j = 36..43, both in ticks of
2^-20 µG, as stated in large_note. They are the totals of middle() and last() in
Uniform2754WorkerThreeLarge.py (docs/reduction/Uniform2754WorkerThreeLarge.md), whose all-parts
run asserts first + middle + last = 520,025,277 = 390,492,639 + 5,284,316 + hm + hf.

Run with assertions enabled, from this directory:  python3 -I -B Uniform2752LargeRowsReplay.py
Standard library only (Large.py compiles and runs its own C prefix program in last()).
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLarge as large

HM, HF = 9286386, 114961936


def main():
    large.check()
    weights = large.early.weights()
    hm = large.middle(weights)
    print("hm ticks", hm, flush=True)
    hf = large.last(weights)
    print("hf ticks", hf, flush=True)
    assert hm == HM, (hm, HM)
    assert hf == HF, (hf, HF)
    assert 390492639 + 5284316 + hm + hf == 520025277
    print("large_note rows hm, hf replayed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()

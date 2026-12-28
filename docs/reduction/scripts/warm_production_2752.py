"""Sensitivity of the merged high-load bank to degree and residual sharing."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_prune_counts_2752 import walk, roots, shared


def counts():
    for q in range(12, 29):
        data = roots(q)
        for big in range(1+(q > 12)):
            for (slot, far, fresh), caps in data.items():
                if shared(q, slot, far, fresh, big):
                    continue
                key = (q, big, slot, far, fresh)
                yield key, walk(q, slot, far, caps, q if big else 12)[1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    passes = dict(counts())
    assert len(passes) == 314
    rows = defaultdict(Counter)
    for key, values in passes.items():
        rows["front" if key[2] < 8 else "rear"].update(values)
    all_rows = rows["front"] + rows["rear"]
    assert all_rows["retained"] == 268030
    print(dict(rows))
    print("largest pass", max(passes.items(), key=lambda kv: kv[1]["stride bits"]))
    for degree, user in [(8, .62), (12, 2.38)]:
        sample = walk(12, 8, False, [479], degree)[0]
        sample["stride bits"] = sample["stride bits"] // (53*degree+4) * (448 if degree == 8 else 640)
        print("sample", degree, sample)
        for metric in ["states", "retained", "bits", "stride bits", "state bits"]:
            hrs = (user-.46) / (3600 * sample[metric])
            print(metric, "rear", round(hrs*rows["rear"][metric], 4),
                  "both", round(hrs*all_rows[metric], 4))

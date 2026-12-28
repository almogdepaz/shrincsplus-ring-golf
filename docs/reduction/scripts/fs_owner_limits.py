"""Inventory old decimal search limits and distinguish verifier projections."""
from collections import Counter, defaultdict
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
KEYS = (9667, 2319, 1183, 10611, 2430, 722181, 898520, 10988)
DEC = rb"|".join(b"_?".join(bytes([d]) for d in str(k).encode()) for k in KEYS)
TOKEN = re.compile(rb"(?<![A-Za-z0-9_])(?:" + DEC + rb")(?![A-Za-z0-9_])")
FIELD = re.compile(rb"\.offers\b|\bmTop(?:2752)?\b|\bmCap(?:2752)?\b|\bJoinTails\b")
PREFILTER = re.compile(rb"9_?6|2_?3|1_?1|1_?0|2_?4|7_?2|8_?9")


def group(name):
    if name.startswith("Uniform2754RimArithmeticReduced"):
        return "histogram"
    if name.startswith(("Uniform2752LowTables1", "Uniform2752TopTables")):
        return "other tables"
    if name.startswith(("Alias29", "Uniform2753", "Uniform2754")):
        return "earlier templates"
    if name.startswith("Uniform2752"):
        return "accounting"
    return "machine and costs"


def main():
    totals = Counter()
    groups = defaultdict(list)
    verifier = 0
    for path in sorted((ROOT / "src").glob("*.lean")):
        code = path.read_bytes()
        hits = sorted({int(x) for x in TOKEN.findall(code)}) if PREFILTER.search(code) else []
        if path.stem.startswith("Verifier"):
            verifier += 1
            assert not hits and not FIELD.search(code), path
        if hits:
            totals.update(hits)
            groups[group(path.stem)].append((path.stem, hits))
    for heading, rows in sorted(groups.items()):
        print(heading, len(rows))
        for name, numbers in rows:
            print(name, *numbers)
    print("all", sum(map(len, groups.values())))
    print("file counts", sorted(totals.items()))
    print("Verifier modules", verifier)
    for file in ("tools/check_verifier_image.py", "src/Uniform2752VerifySegments.lean"):
        assert not TOKEN.search((ROOT / file).read_bytes()), file


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()

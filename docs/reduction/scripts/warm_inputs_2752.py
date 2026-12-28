"""Index repaired warm proof obligations and check the terminal transcripts."""

import hashlib
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import warm_charge_2752 as charge

W = "Uniform2754ChainWarmProof"
H = W + "TraceLagHorner"


def inputs():
    expected = {}

    def add(module, *names):
        assert module not in expected
        expected[module] = names

    for q, suffix, name in [(3, "Q3", "Three"), (4, "FourPrice", "Four"),
                            (5, "FiveTightPrice", "FiveTight")]:
        add(W+suffix, f"checkedQ{q}", "load"+name)
    for q, suffix in enumerate(("Q3Start", "FourEndpoints", "FiveTightStart"), 3):
        add(W+suffix, f"billQ{q}")
    add(W+"SixPrice", "cost", "invoice", "loadSix")
    add(W+"SevenPackedPrice", "cost", "invoice", "loadSeven")
    add(W+"TraceLagWidth", *(f"width{q}" for q in range(8, 29)))
    add(H+"MenuQ8Groups", "groupsReady")
    add(H+"MenuQ8Ready", "menusReady", "bandsReady")
    add(H+"MenuQ8Total", "suppliedEq", "loadEightVia")
    add(H+"MenuQ8Load", "exactTotals", "loadEight")
    add(H+"AnyGeneratedTrial", "computedOk")
    add(H+"AnyShare", "sharedOk")
    for q in range(8, 29):
        stem = H + ("MenuQ8" if q == 8 else f"AnyQ{q}")
        add(H+f"WideBatch{q}", "ready1", "ready2")
        if q == 8:
            add(stem+"Safe", "safe1")
            add(stem+"AllSafe", *(f"safe{m}" for m in range(2, 16)))
        else:
            add(stem+"Bands", *(f"safe{m}" for m in range(1, 16)))
            add(stem+"Frozen", "suppliedEq")
            add(stem+"Load", "bandsReady", "totals", f"load{q}")
            if q < 12:
                add(stem+"Ready", "pricesOk", "menuOk")
        for m in range(1, 16):
            prefix = f"projection{m}K" if q == 8 else f"cell{m}k"
            add(stem+f"Cash{m}", *(prefix+str(k) for k in range(q+1)))
    requests = "".join(f"{charge.FIX}:src/{name}.lean\n" for name in expected)
    data = subprocess.check_output(["git", "cat-file", "--batch"], cwd=charge.ledger.ROOT,
                                   input=requests.encode())
    pos = tests = 0
    for module, names in expected.items():
        end = data.index(b"\n", pos)
        size = int(data[pos:end].split()[2])
        body = data[end+1:end+1+size].decode()
        pos = end+2+size
        found = set(re.findall(r"^(?:theorem|def) (\w+)", body, re.M))
        assert set(names) <= found, (module, set(names)-found)
        audit = re.search(r"Q(\d+)(Safe|Bands)$", module)
        if audit:
            q = int(audit[1])
            cap = 5 + (q >= 9) + (q >= 12) + (q >= 17) + (q >= 24)
            for token in (f"(List.range ({cap+1}-k))", "(List.range (k+1))",
                          f"(List.range ({q+1}-k-b))", f"totalBand {q} {cap} k j b p m",
                          "< 2^1472", f"(List.range {cap+1}).all"):
                assert token in body, (module, token)
            tests += 15*sum((k+1)*(q+1-k-b) for k in range(cap+1) for b in range(cap-k+1))
    assert pos == len(data)
    print("packing test positions", tests)
    print("indexed", sum(map(len, expected.values())), "names in", len(expected), "modules")


def transcripts(files):
    # Reconstitute the individual runs even when the user combined load ranges.
    parts = {}
    for path in files:
        for row in path.read_text(encoding="ascii").splitlines(keepends=True):
            if row.startswith("load ") and " policy " in row:
                q = int(row.split()[1])
                parts[q] = []
            if not row.startswith("total in billionths"):
                parts[q].append(row)
    assert set(parts) == set(range(3, 29))

    def note(name):
        return (Path(__file__).resolve().parents[1] /
                f"Uniform2754WorkerThree{name}.md").read_text(encoding="utf-8")

    for lo, hi, name in ((3, 9, "Walk"), (10, 12, "Spill")):
        body = "".join("".join(parts[q]) for q in range(lo, hi+1))
        subtotal = sum(int(parts[q][-1].split()[-1]) for q in range(lo, hi+1))
        body += f"total in billionths of a micro-unit {subtotal}\n"
        assert hashlib.sha256(body.encode("ascii")).hexdigest() in note(name)
    expected = dict(re.findall(r"\| (\d+) \| `([0-9a-f]{64})` \|",
                               note("HighWalk") + note("LastWalk")))
    for q in range(13, 29):
        matches = [row.strip().split()[-1] for row in parts[q] if row.startswith("upper bounds ")]
        assert matches == [expected[str(q)]]
    print("matched Walk and Spill stdout and 16 high-load mantissa/exponent digests")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    inputs()
    charge.main()
    if sys.argv[1:]:
        transcripts([Path(name) for name in sys.argv[1:]])

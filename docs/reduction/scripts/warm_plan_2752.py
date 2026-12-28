"""Tracked import footprints and high-load gate arithmetic for the warm proof."""

import ast
import csv
from collections import Counter
import io
from math import comb
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_inputs_2752 import H, W, charge

sys.path.insert(0, str(charge.ledger.ROOT / "tools"))
from build import EXTERNAL_ROOTS, header_imports

J = "Uniform2754ChainRadiusProofJointShift"
DIRECT = {W + s for s in ("Q3", "FourPrice", "FiveTightPrice", "SixPrice", "SevenPackedPrice")}
DIRECT.add(H + "MenuQ8Load")
DIRECT.update(H + f"AnyQ{q}Load" for q in range(9, 29))
TERMINAL = {J + s for s in ("LightSmallUse3to5", "LightSmallUse6to7", "ReplayQ8",
                            "ReplayQ9To15", "ReplayQ16", "ReplayQ17", "ReplayQ18",
                            "ReplayQ19", "LightJoined", "Joined", "Deck")}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=charge.ledger.ROOT)


def sources():
    names = git("ls-tree", "-r", "--name-only", charge.FIX, "src").decode().splitlines()
    paths = {s[4:-5].replace("/", "."): s for s in names if s.endswith(".lean")}
    data = subprocess.check_output(["git", "cat-file", "--batch"], cwd=charge.ledger.ROOT,
                                   input="".join(f"{charge.FIX}:{s}\n" for s in paths.values()).encode())
    sizes, imports = {}, {}
    pos = 0
    for name in paths:
        end = data.index(b"\n", pos)
        n = int(data[pos:end].split()[2])
        body = data[end+1:end+1+n].decode()
        pos = end+2+n
        sizes[name] = n
        imports[name] = set(header_imports(body))
    assert pos == len(data)
    return sizes, imports


def main():
    sizes, imports = sources()
    with io.StringIO(git("show", charge.FIX + ":tables/EXCLUDED.csv").decode()) as f:
        excluded = {r["module"]: int(r["bytes"]) for r in csv.DictReader(f)}

    def closure(roots):
        assert roots <= sizes.keys(), roots - sizes.keys()
        seen = set()
        todo = set(roots)
        while todo:
            name = todo.pop()
            if name in seen or name.split(".")[0] in EXTERNAL_ROOTS:
                continue
            seen.add(name)
            todo.update(imports.get(name, ()))
        return seen

    def report(label, names):
        missing = names - sizes.keys()
        print(label, len(names)-len(missing), sum(sizes.get(n, 0) for n in names),
              "frontier", len(missing), sum(excluded.get(n, 0) for n in missing),
              "unpriced", len(missing-excluded.keys()))

    a, b = closure(DIRECT), closure(TERMINAL)
    report("direct", a)
    report("terminal", b)
    report("shared", a & b)
    report("union", a | b)
    report("warm modules", {n for n in a | b if n.startswith(W)})
    report("joint shift modules", {n for n in a | b if n.startswith(J)})
    report("direct only", a-b)
    report("terminal only", b-a)


def estimates(log=None):
    rows = {}
    names = ("list_entries list_bytes peak projected_source_bytes",
             "rows dot_rows nonzero bytes sparse_bytes",
             "proposals nat_bytes grid_bytes")
    note = Path(__file__).resolve().parents[1] / "Uniform2754WorkerThreeLastWalk.md"
    tables = note.read_text().split("## 5. How much data")[1].split("### ")
    for part, fields in zip(tables, names, strict=True):
        for line in part.splitlines():
            if re.match(r"^\| (19|2[0-8]) \|", line):
                q, *values = map(int, line.strip("|").replace(",", "").split("|"))
                rows.setdefault(q, {}).update(zip(fields.split(), values, strict=True))
    assert set(rows) == set(range(19, 29))
    if log:
        lanes = {}
        totals = set()
        for line in Path(log).read_text().splitlines():
            prefix, obj = line.split("{", 1)
            q, kind, *tail = prefix.split()
            q = int(q)
            row = ast.literal_eval("{" + obj)
            assert row.keys() == rows[q].keys() - {"peak"}
            assert all(type(x) is int and x >= 0 for x in row.values())
            if kind != "total":
                assert tail[0] == "max_gross_bits" and (q, int(kind)) not in lanes
                lanes[q, int(kind)] = (int(tail[1]), Counter(row))
                continue
            assert q not in totals
            totals.add(q)
            cols = [lanes[q, u] for u in (16, 32, 64)]
            assert sum((col for _, col in cols), Counter()) == row
            assert dict(row, peak=max(z for z, _ in cols)) == rows[q]
        assert totals == set(rows) and len(lanes) == 30
        print("checked all 30 lane reports against the three size tables")
    high = range(20, 29)
    total = sum((Counter(rows[q]) for q in high), Counter())
    del total["peak"]
    print("high totals", dict(total), "peak", max(rows[q]["peak"] for q in high))
    for qs in (range(3, 20), high):
        columns = 3 * sum(q+1 for q in qs)
        print("loads", qs[0], qs[-1], "prefix", 7*columns, "ticket", 24*len(qs),
              "updates", 18*len(qs), "fit columns", 6*columns)
    print("high map blocks", sum(54*((q+2)//2) for q in high))
    print("high list-only saving", total["projected_source_bytes"]-total["list_bytes"])



def memory():
    for q in (20, 28):
        def slots(variables, tags):
            return sum(comb(tags, j)*3**j*comb(q+variables-j, variables)
                       for j in range(tags+1))

        windows = slots(4, 3)
        blocks = slots(5, 2)
        panel = slots(3, 1)
        dense = 5*windows + 3*blocks
        sliced = 5*windows + 3*panel
        print("q", q, "windows", windows, "blocks", blocks, "panel", panel,
              "bytes at 16 per slot", 16*dense, 16*sliced)


def receipts(paths):
    """Check terminal row order and conversion to total_le_ceiling units."""
    from Uniform2754WorkerThreeSixInputs import WIDTHS, weight

    bills, recorded = {}, {}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            fields = line.split()
            if line.startswith("load ") and fields[2] == "policy":
                q = int(fields[1])
                assert q not in bills
                bills[q] = {}
            elif line.startswith("stages "):
                u = int(fields[1])
                row = list(map(int, fields[2:10]))
                assert len(row) == 8 and row[-1] == 0 and min(row) >= 0
                assert fields[10:] == ["sum", str(sum(row))] and u not in bills[q]
                bills[q][u] = row
            elif line.startswith("load ") and fields[2] == "total":
                assert int(fields[1]) == q and q not in recorded
                recorded[q] = int(fields[3])
    assert bills.keys() == recorded.keys() == set(range(3, 29))
    digits = []
    for q, rows in bills.items():
        assert set(rows) == set(WIDTHS)
        units = []
        for j in range(24):
            b, i = divmod(j, 3)
            u = WIDTHS[i]
            c = rows[u][7-b]
            w = weight(u, q)
            assert w > 0
            # Largest allowed raw ticket ratio at this ceiling.
            num, den = c*w.denominator, 10**9*w.numerator
            assert num*w.numerator*10**15 == c*10**6*den*w.denominator
            units.append(c*10**6)
            digits.append(c)
        assert sum(units) == recorded[q]*10**6
    assert len(digits) == 624 and sum(digits) == 103713903664
    print("terminal units", len(digits), sum(digits), "max", max(digits),
          "decimal bytes", len("[" + ",".join(map(str, digits)) + "]\n"))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (1, 2, 4):
        raise SystemExit("Run with assertions enabled and optionally CheckSize [Walk HighWalk]")
    main()
    memory()
    estimates(*sys.argv[1:2])
    if len(sys.argv) == 4:
        receipts(sys.argv[2:])

"""Rebuild the selected component from scratch and audit every rounded digit."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import warm_dual_check_2752 as dual
import warm_dual_input_2752 as inputs
import warm_interval_2752 as interval
import warm_menu_2752 as menu
import warm_menu_fields_2752 as fields
import warm_round_2752 as price
import warm_source_2752 as source


def compare(name, value):
    path = SRC / f"Warm{name}2752.lean"
    assert path.read_bytes() == value.encode(), path.name
    print(path.name, "matched", path.stat().st_size, "bytes", flush=True)


def audit(name, rows, shift):
    text = (SRC / "WarmSource2752.lean").read_text()
    body = text.split(f"def {name} :")[1].split("  | _ =>")[0]
    literals = re.findall(r"\| (\d+) => (0x[0-9a-f]+)", body)
    table = {int(i): int(w, 16) for i,w in literals}
    assert len(table) == len(literals) and all(i < len(rows) for i in table)
    count = 0
    for n,row in enumerate(rows):
        word = table.get(n, 0)
        for i,x in enumerate(row):
            word,u = divmod(word, 1<<176)
            assert u == (x+(1<<shift)-1)>>shift, (name,n,i)
            assert max(0,u-1)<<shift <= x <= u<<shift
            count += 1
        assert word == 0
    return count


def check():
    for slot in [0,1,2,3,8,9,10,11]:
        for far in range(1+(slot<4)):
            fields.check(slot,far,menu.inputs(slot,far)[1])
    front,rear = price.inputs()
    menu.check(front,rear)
    compare("Menu",menu.generate())
    m = price.moments
    nums = m.numerators(m.ROOT,28)
    raw = [[nums[c,i] for i in range(29-c)] for c in range(6)]
    compare("DualInput",inputs.generate(raw))
    diff = m.differences(nums,28)
    base = [[diff.get((c,i),0) for i in range(29)] for c in range(6)]
    compare("DualCheck",dual.generate(base))
    prices = price.prices(base)
    compare("Source",source.generate(front,rear,prices))
    tags = ("lowA","highA","lowB","highB","lateG","debtG")
    shifts = (1073,1073,1105,1105,4077,4077)
    counts = [audit(*args) for args in zip(tags,(*front,*rear,*prices),shifts,strict=True)]
    assert counts == [136,136,210,210,200,200]
    print("digits",sum(counts))
    interval.check(front,rear,prices)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()

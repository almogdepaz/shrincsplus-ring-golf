"""Replay the field checks directly on the fee literals."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from warm_menu_2752 import inputs, guide


def check(slot,far,fees):
    t = slot+25
    top = 7 if t>34 else 8
    loss = 1<<(9-top)
    lo,hi = (512,768) if far else (0,512)
    totals = {f[0]:0 for f in fees}
    for j in range(top+1):
        size = (1<<j if j else 0) if slot<4 else (1<<j)//2+1
        half = 512>>j
        tally = 0
        for x in range(size):
            v = min(hi,(2*x+1)*half)-max(lo,max(0,2*x-1)*half)-loss
            if v>0:
                tally += 1<<(16*v)
        restored = 0
        for v in totals:
            n = tally>>(16*v)&65535
            restored += n<<(16*v)
            if not n:
                continue
            a = n<<10
            if slot<4:
                b = (1<<j)*(1+(not far and v==half-2))
            else:
                b = 1<<(10+j-min(44-t,9 if v==half-loss else 10))
            age = t+j-29
            w = 1<<max(0,11-max(9,age-3)) if t>32 and age>=9 else 0
            totals[v] += a+(b<<32)+(a*w<<64)+(b*w<<96)
        assert restored == tally
    prev = 513
    for v,a,b,c,d,policy in fees:
        assert 0<v<prev and v%2==0 and a>0
        assert max(a,b,c,d)<1<<32
        assert policy>>1024==0 and all(policy>>(2*i)&3!=3 for i in range(512))
        assert totals[v] == a+(b<<32)+(c<<64)+(d<<96)
        prev = v


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = Path(__file__).resolve().parents[3]/"src"
    assert hex(guide.cap(28)) in (src/"WarmMenuFields2752.lean").read_text()
    data = (src/"WarmMenu2752.lean").read_text()
    count = 0
    for slot in [0,1,2,3,8,9,10,11]:
        for far in range(1+(slot<4)):
            cap,fees = inputs(slot,far)
            name = f"fees{slot}_{far}"
            text = data.split(f"def {name} : List Fee := [")[1].split("]")[0]
            assert fees == [tuple(int(x,0) for x in row.split(", ")) for row in re.findall("⟨(.*?)⟩",text)]
            assert f"cook x {cap} {name}" in data
            check(slot,far,fees)
            count += len(fees)
    print("levels",count,"policy entries",512*count)

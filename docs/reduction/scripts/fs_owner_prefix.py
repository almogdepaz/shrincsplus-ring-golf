"""Check prefix loss margins, address masses, bit locations and HT exit charges."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts/budget2752"))
import shapes2752 as shapes


def repeats(rows):
    return sum((2 << d)*mult*comb(n,2) for d,(n,mult) in enumerate(rows))


def loss():
    for w, tail, h, units in [(16,[616],25,39), (32,[162,274],17,17),
                              (64,[162,77,211],15,27)]:
        extra = [(n,1) for n in tail]+[(h,8),(5,8)]
        a = repeats([(9667,1),(2319,1),(1183,1)]+extra)
        b = repeats([(12250,1),(2640,1),(1250,1)]+extra)
        assert 0 < a < b < 2**30
        assert Q(units*1023,2**46)+Q(b,2**119) < Q(39,2**36)
        print("owner",w,a,b)
    ht = repeats([(n,1) for n in (11800,2540,1214,448,293,129,74,64,8)])
    assert Q(ht,2**119) < Q(1,2**86)
    print("HT0",ht)


def mass():
    rows = [sum((745 if b<960 else 820) if d<312 else (820 if b<960 else 828)
                for b in range(992)) for d in range(412)]
    assert rows == [741440]*312+[813696]*100
    assert sum(rows) == 312698880
    assert Q(max(rows),sum(rows)) < Q(6,2160)
    assert Q(828,sum(rows)) <= Q(36,2160*4992)
    bits = {(0x59000+64*d+c//8,c%8) for d in range(412) for c in range(512)}
    assert len(bits) == 412*512 and max(bits) == (0x5f6ff,7)
    assert 0x58000+412 <= 0x58200 and 0x58200+27*8 <= 0x59000
    print("max pair mass",Q(max(rows),sum(rows)*512),"locations",len(bits))


def charges():
    for i,(fixed,offers,limit) in enumerate([(570411,1100000,1870411),
                                              (917683,1090041,2210765),
                                              (570411,1328199,2100739)]):
        slots = shapes.reads(shapes.HT[i])
        if not i:
            slots += 2*(11800-10611)+4*(2540-2430)
        hard = 2*slots-(0 if i else 512*8)
        assert fixed+offers+hard+1 <= limit
        print("HT",i,hard,fixed+offers+hard,limit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    loss()
    mass()
    charges()

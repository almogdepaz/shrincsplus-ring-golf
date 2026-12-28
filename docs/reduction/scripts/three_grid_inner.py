"""Two prefixes that differ by one helper supplying the inner child."""
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location("early",Path(__file__).with_name("three_grid_early.py"))
E = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)


def test(inner):
    # Target site zero throughout. Include all 14 original helpers.
    codes = [4,514,513,513,6150,6149 if inner else 4096]+[4096]*8
    assert all(0<=x<16<<12 for x in codes)
    assert tuple(2*x+a for x,a in zip(codes[1:4],(0,1,0)))==(1028,1027,1026)
    target,low = (0,0,4,8),(0,4,8,0)
    words = E.B.words("middle")
    assert words[target]>0 and words[low]>0
    for d in range(12):
        sites = [x>>(11-d) for x in codes]
        seen = {x%2049 for x in sites}
        sends = [i for i,x in enumerate(sites) if (x^1)%2049==1]
        hit = any(i!=5 or d<8 or low[d-8]>=target[d-8] for i in sends)
        direct = 1 in seen or hit
        children = {(2*x+a)%2049 for x in seen for a in range(2)}
        original = direct or {2,3}<=children
        projected = direct or (d<11 and 3 in children)
        witness = direct or (d<11 and 3 in children and 2 in children)
        if d<10:
            assert direct
        if d==10:
            assert not sends and 1 not in seen and 3 in children
            assert (2 in children)==inner
        if d==11:
            assert sends==([5] if inner else [])
        assert original==(d<10 or d==10 and inner)
        assert projected==(d<11) and witness==original
    print(codes[5],"first original miss",11 if inner else 10,"first projected miss",11)


if __name__=="__main__":
    test(False)
    test(True)

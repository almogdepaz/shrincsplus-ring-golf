"""Finite checks for the opening restriction. No replay tables required."""
from itertools import product

MOD = 2049


def step(x,bit):
    return (2*x+bit)%MOD


def roll(x,bits):
    for bit in bits:
        x = step(x,bit)
    return x


def marker(bit,g,v):
    # Parent translated to 0. Return the marker site at depth g+1.
    w = 1 << g
    return (1024+v if bit else 2*w-1-1024-v)%MOD


def no_near(delta):
    offsets = {delta}
    for slot in range(4):
        for x in offsets:
            assert x%MOD
            assert not {step(x,0),step(x,1)}.intersection({0,1})
            for grade in range(8):
                if grade and slot+grade+2 > 4:
                    continue
                for g in ([grade,grade+1] if grade else [0]):
                    span = 2 << g
                    descendants = {(span*x+y)%MOD for y in range(span)}
                    for bit in range(2):
                        for point in range((1 << g)//2 + 1):
                            assert marker(bit,g,point) not in descendants
        offsets = {(2*x+a-b)%MOD for x in offsets for a,b in product(range(2),repeat=2)}


def check():
    for delta in range(1,16):
        no_near(delta)
        no_near(-delta)
    for bit,g in product(range(2),range(2)):
        width = 1 << g
        far = marker(bit,g,0)
        old = marker(bit,g,width)
        center = roll(bit,[1-bit]*g)
        common = step(old,bit)
        assert common == step(center,1-bit)
        outward = step(old,1-bit)
        ghost = roll(1-bit,[bit]*(g+1))
        assert ghost == outward
        assert far != old
        for turn in (0,1):
            # Physical near turn is the complement of the carrier turn.
            if 1-turn == bit:
                assert step(old,1-turn)==step(center,turn)
            else:
                assert step(old,turn)==step(center,1-turn)
                assert step(old,1-turn)==ghost
        for lag in range(g+1,4):
            for suffix in product(range(2),repeat=lag-g-1):
                for target in product(range(2),repeat=lag):
                    diff = roll(outward,suffix)-roll(bit,target)
                    assert 1 <= (1-2*bit)*diff <= 15
    for j in range(1,28):
        b = 4*((j+4)//4)
        for w,g in product((16,32,64),range(2)):
            if j+2+g>b:
                assert ((w << (j+1+g))+MOD-1)//MOD <= 1 << b
    print("Both orientations, both near generations and all cut offsets passed.")


if __name__ == "__main__":
    check()

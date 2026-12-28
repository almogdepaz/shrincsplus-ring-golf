"""Check the silent-inner geometry and the provisional row transfers."""
from pathlib import Path
import re

M = 2049


def geometry():
    # Target turns b at the witness slot and c at the next slot.
    seen = set()
    for b in (0, 1):
        sibling = 1 - 2*b
        for x in range(M):
            pair = {(2*x+a) % M for a in (0, 1)}
            if (2*sibling+b) % M not in pair or x == sibling % M:
                continue
            assert 2*x % M == sibling % M
            for c in (0, 1):
                for a in (0, 1):
                    after = (2*x+a-c) % M
                    if after == (1-2*c) % M or (2*x+1-a-c) % M == (1-2*c) % M:
                        continue
                    if after == 0:
                        # A centered parent either visits or sends on the next turn.
                        continue
                    assert a == c and c != b and after == sibling % M
                    seen.add((b, c, a))
    assert seen == {(0, 1, 1), (1, 0, 0)}


def history():
    # Target prefix 000000000001, role order far, middle, near.
    codes = [4, 1536, 1537, 1537, 6149, 2053] + [3 << 12]*8
    assert all(0 <= x < 16 << 12 for x in codes)
    for d in range(12):
        sites = [x >> (11-d) for x in codes]
        sibling = int(d != 11)
        direct = any(x % M == sibling or (x ^ 1) % M == sibling for x in sites)
        pairs = [{(2*x+a) % M for a in (0, 1)} for x in sites]
        if d < 10:
            assert direct  # Choose equal ranks on sends.
        if d == 10:
            assert not direct
            assert [i for i,p in enumerate(pairs) if 2 in p] == [4]
            assert [i for i,p in enumerate(pairs) if 3 in p] == [5]
        if d == 11:
            assert not direct and not {0,1} <= set.union(*pairs)
            assert (sites[4]-1) % M == 1
        x = sites[4]
        assert x % M != sibling and (x ^ 1) % M != sibling
        if d < 11:
            assert 3 not in pairs[4]
    # Reflect relative differences and complement the role turns.
    assert [(1-x) % M for x in codes[1:4]] == [514,513,513]


def transfers():
    note = Path(__file__).resolve().parents[1] / 'ThreeGridSix.md'
    rows = [tuple(map(int, row)) for row in re.findall(
        r'^\|(\d+)\|(\d+)\|(\d+)\|\d+\|$', note.read_text(), re.MULTILINE)]
    assert [i for i,x,y in rows] == list(range(11))
    need = sum(max(0,x+1-y) for i,x,y in rows)
    room = sum(max(0,y-x-1) for i,x,y in rows)
    assert need <= room
    net = 0
    for i,x,y in rows:
        delta = x+1-y if x>=y else -(need*(y-x-1)//room)
        if i == 10:
            delta = -net
        net += delta
        assert y+delta >= x+1
        print(i, x, y, delta, y+delta)
    assert net == 0
    print('total', sum(x for i,x,y in rows), sum(y for i,x,y in rows), need)


if __name__ == '__main__':
    geometry()
    history()
    transfers()

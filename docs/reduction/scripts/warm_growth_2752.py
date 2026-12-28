"""Cross-multiplied integer certificates for the menu growth lemma."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import menu


def bound(radius):
    def apply(slot, far, old):
        b = 1 << (19 if slot < 8 else 21)
        total = 0
        for a, u, c, v in menu(slot, far, radius).values():
            mass = max(a, 194*u)+u+max(c, 194*v)+v
            assert mass < b
            total += mass
            new = (old*b+b-mass-1)//(b-mass)
            assert old*b+new*mass <= new*b and old <= new
            old = new
        assert total <= b
        return old

    front = []
    for d in range(4):
        suffix = 1024
        for slot in reversed(range(d+5, 8)):
            suffix = apply(slot, False, suffix)
        x, y = apply(d, False, suffix), apply(d, True, suffix)
        b = 1 << 19
        combined = x+(1026*y+b-1)//b
        assert x*b+1026*y <= combined*b
        front.append(combined)
    rear = 1024
    for slot in reversed(range(8, 12)):
        rear = apply(slot, False, rear)
    assert max(rear, *front) < 16*1024
    return front, rear


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for radius in (2, 4):
        print(radius, *bound(radius))

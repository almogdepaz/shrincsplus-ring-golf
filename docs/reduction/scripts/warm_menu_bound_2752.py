"""Exact geometric factors for the two menu recursions, independent of policy."""
from fractions import Fraction
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuGuide as guide


def factor(slot, far, radius, bits):
    unit = 1<<bits
    fields = guide.menu(slot,far,radius)
    masses = [max(a,194*b)+b+max(c,194*d)+d for a,b,c,d in fields.values()]
    assert sum(masses) <= unit
    assert max(masses) < unit
    return prod(Fraction(unit,unit-m) for m in masses)


def bounds():
    front = rear = Fraction(1)
    for rad in (2,4):
        for d in range(4):
            near = factor(d,False,rad,19)
            far = factor(d,True,rad,19)
            early = prod(factor(i+4,False,rad,19) for i in range(d+1,4))
            front = max(front,(near + Fraction(1026,1<<19)*far)*early)
        rear = max(rear,prod(factor(i,False,rad,21) for i in range(8,12)))
    return front,rear


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for title,value in zip(("front","rear"),bounds()):
        print(title, (value.numerator*1000+value.denominator-1)//value.denominator)
        assert value < 16
    assert 51*15+4 <= 896 and 53*19+4 <= 1024
    assert 51*28+4 == 1432 and 53*28+4 == 1488

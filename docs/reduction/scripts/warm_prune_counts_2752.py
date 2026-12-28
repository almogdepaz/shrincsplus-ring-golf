"""Count live slot work at every high load after reachability pruning."""
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_menu_share_2752 import g, shared


def roots(q):
    groups = defaultdict(set)
    for d in range(4):
        for w in [512, 256]:
            for k in range(q+1):
                cap = w-g.window(q, 7-d, w)-2*q-k*((2 << d)-2)
                if cap > 0:
                    groups[d, w == 256, False].add(cap)
    for i in [1, 2, 3]:
        cap = g.invoice(q, 29+i, q)
        if cap > 0:
            groups[4+i, False, False].add(cap)
    for i in range(4):
        for h in ([q, 0, 1, 2, 3, 4, 5, 10, 11] if i >= 2 else [q]):
            cap = min(g.invoice(q, 33+i, n) for n in range(h+1))
            if cap > 0:
                groups[8+i, False, True].add(cap)
                if h == q and i < 3:
                    groups[8+i, False, False].add(cap)
    return groups


def walk(q, slot, far, caps, D):
    levels = list(reversed(g.menu(slot, far, 2)))

    @cache
    def children(i, r):
        if r <= 0 or i == len(levels):
            return []
        v = levels[i]
        act = g.code(q, slot, v, r)
        if act == 0:
            return []
        if act == 1:
            return [(i, r-u, 1) for u in levels[i:]]
        return [(i+1, r-j*v, j) for j in range(1+min(D, (r+v-1)//v))]

    @cache
    def need(i, r):
        if r <= 0:
            return 0
        if i == len(levels):
            return D+1
        return min((d+need(t, u) for t, u, d in children(i, r)), default=0)

    @cache
    def paths(i, r, degree):
        if degree < need(i,r) or not children(i,r):
            return 0
        return 1+sum(paths(t,u,degree-d) for t,u,d in children(i,r))

    untrimmed = set()

    def full(i, r):
        if (i, r) in untrimmed or not children(i, r):
            return
        untrimmed.add((i, r))
        for t, u, _ in children(i, r):
            full(t, u)

    seen = set()
    active = Counter()

    def visit(i, r, degree):
        if (i, r, degree) in seen or degree < need(i, r) or not children(i, r):
            return
        seen.add((i, r, degree))
        active[i, r] = max(active[i, r], degree)
        for t, u, d in children(i, r):
            visit(t, u, degree-d)

    def counts(states):
        stats = Counter()
        for i, r, degree in states:
            stats['states'] += 1
            line = (D+1)**(2 if slot >= 8 else 1)*((53 if slot >= 8 else 51)*D+4)
            stats["state bits"] += line*(degree+1)
            for t, u, d in children(i, r):
                if d <= degree:
                    stats['considered'] += 1
                    if need(t, u)+d <= degree:
                        stats['retained'] += 1
                        stats['stride bits'] += line*(degree+1)
                        stats['span bits'] += line*(degree+1-need(i, r))
                        stats['bits'] += (degree+1)**(3 if slot >= 8 else 2)*(
                            (53 if slot >= 8 else 51)*degree+4)
        return stats

    for r in sorted(caps):
        full(0, r)
        visit(0, r, D)
    out = counts(seen), counts((i, r, d) for (i, r), d in active.items())
    out[1]["original"] = len(untrimmed)
    out[1]["original terms"] = sum(len(children(i, r)) for i, r in untrimmed)
    assert set(active) <= untrimmed
    out[1]["paths"] = sum(paths(0,r,D) for r in caps)
    paths.cache_clear()
    need.cache_clear()
    children.cache_clear()
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    agg = defaultdict(Counter)
    for q in range(12, 29):
        data = roots(q)
        for big in range(1+(q > 12)):
            for (slot, far, fresh), caps in data.items():
                if shared(q, slot, far, fresh, big):
                    continue
                parts = walk(q, slot, far, caps, q if big else 12)
                for mode, result in zip(("separate", "merged"), parts, strict=True):
                    tag = "rear" if slot >= 8 else "front"
                    agg[tag, mode].update(result)
                    agg[tag, mode]['passes'] += 1
    assert agg["front", "merged"]["original"] == 71092
    assert agg["rear", "merged"]["original"] == 27895
    assert sum(agg[t, "merged"]["original terms"] for t in ("front", "rear")) == 504088
    for key, row in sorted(agg.items()):
        print(*key, dict(row))
    for i, (root, slot, far, degree) in enumerate([(461,0,False,4),(214,0,True,4),(479,8,False,8)]):
        a, b = walk(12, slot, far, [root], degree)
        assert a["states"] == [6, 8, 41][i]
        print("pilot", i, dict(a), dict(b))

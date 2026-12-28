"""Size an exact menu registry and count work for single-slot production."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_trim_2752 import g, groups, roots, schedule, shared
from warm_prune_counts_2752 import walk


def pack(items, bits):
    assert all(0 <= n < 1 << bits for n in items)
    return sum(n << (bits*i) for i, n in enumerate(items))


def emit(name, numbers):
    text = ',\n  '.join(hex(x) for x in numbers)
    return f'def {name} : List Nat :=\n  [{text}]\n\n'


def registry():
    actions, fields, plans = [], [], []
    rows = []
    for q in range(12, 29):
        data = roots(q)
        for s in range(12):
            if s == 4:
                continue
            for v in reversed(g.menu(s, False, 2)):
                actions.append(pack([g.code(q, s, v, r) for r in range(1, 513)], 2))
            if q == 12:
                for far in range(1+(s < 4)):
                    for v, f in reversed(g.menu(s, bool(far), 2).items()):
                        fields.append(pack([v, *f], 32))
        for big in range(1+(q > 12)):
            degree = q if big else 12
            for (s, far, fresh), rs in data.items():
                if shared(q, s, far, fresh, big):
                    continue
                batches = groups(degree, s, sorted(rs)) if s >= 8 else [sorted(rs)]
                for caps in batches:
                    levels, table = schedule(q, s, degree, caps)
                    assert [v for v, _ in levels] == list(reversed(g.menu(s, far, 2)))
                    head = pack([q, s, int(far), int(fresh), degree, len(caps), len(levels)], 8)
                    plans.append(head + (pack(caps, 10) << 56))
                    for row in table:
                        entries = [r-1+(d << 9) for r, d in sorted(row.items())]
                        assert len(row) < 512
                        plans.append(len(row)+(pack(entries, 14) << 9))
                    stats = walk(q, s, far, caps, degree)[1]
                    assert stats['states'] == sum(map(len, table))
                    width = degree//2+2
                    volume = stats['span bits']
                    if s >= 8:
                        volume = volume//((degree+1)**2)*width**2
                    rows.append((q, s, degree, fresh, caps, stats['states'], volume))
    src = emit('policies', actions)+emit('fields', fields)+emit('plans', plans)
    return src, rows


def report():
    src, rows = registry()
    front = [r for r in rows if r[1] < 8]
    rear = [r for r in rows if r[1] >= 8]
    assert (len(front), len(rear)) == (203, 141)
    assert sum(r[-2] for r in front) == 47947
    assert sum(r[-2] for r in rear) == 19714
    print('registry bytes', len(src.encode()), 'with lane schedule', len(src.encode())+452380)
    for tag, part in [('front', front), ('rear', rear)]:
        print(tag, len(part), sum(r[-2] for r in part), sum(r[-1] for r in part),
              'largest', max(part, key=lambda x: x[-1]))
    for r in rear:
        if r[0] == r[2] == 28 and r[3]:
            print(r)
    for marginal, bits in [(.32, 232544000), (.12, 18543168)]:
        f = (203*.46+marginal*108610766042/bits)/3600
        r = 141*4*2.88/3600
        total = f+r+.358+.12946
        print('hours', f, r, total, 'remaining us', (3-total)*3600e6/104496100)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    report()

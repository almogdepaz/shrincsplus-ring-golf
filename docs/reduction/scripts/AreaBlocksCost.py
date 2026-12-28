"""Price the coarse area bounds of docs/reduction/AreaBlocks2752.md in μG.

Run from the repository root: python3 -I -B docs/reduction/scripts/AreaBlocksCost.py
It compiles AreaBlocksModel.cpp (clang++), runs it over the model grid (first generation m 0-5,
price p in 5, 7, 9, 11 thousandths, the four (x, e) nodes, L 1-36) and over blocks D = 4, 8, 16
at the node e = 8 (x = 0.2 for r >= 2, x = 0 for r = 0; sides at gaps L-1 and L as in
areaGenerated; last block clipped), then bounds the increase of the incomplete line by

    sum over rows of tail * (worst ratio coarse / exact - 1)

where tail is the L > 8 area share of each row (data/IncompletePackJoinRows.csv), the worst ratio
is taken over every root r <= q and every length L of the row, and the exact side is the model's
own choice: the minimum over p of the chord over the nodes (4, 6, 8), times premium(p, 0) from the
row's moments (data/IncompleteStageMoments.csv), as in pack_join_incomp.py.  Every rate row is
non-negative, so this bounds the dot products the row takes.

The two inputs are generated data and are not in git; data/README.md ("Incomplete area blocks")
gives their sha256 and the pipelines that produce them.  Pass their paths as
    AreaBlocksCost.py STAGE_MOMENTS_CSV PACK_JOIN_INCOMP_CSV
(default data/IncompleteStageMoments.csv and data/IncompletePackJoinRows.csv); both hashes are
checked before use.
"""
import csv, hashlib, math, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
NODES = ((0, 8), (40, 4), (120, 6), (200, 8))
PRICES = (5, 7, 9, 11)
SHA = {'moments': '0bdf543c440c440e1485f6d6cf88501e32a887d3af949f71717aa4e54373e75c',
       'rows': '8ef3d7004da67dfaae9c9df69aeb7970fcb0a4177e47b794f6e2c50ecc15b7ac'}


def gaps():
    g = {}
    for f in ('Uniform2754OrdinaryGapLimits.lean', 'Alias29WaveGaps.lean'):
        s = open(os.path.join(ROOT, 'src', f)).read()
        for m in re.finditer(r"def gaps(\d+) : ℕ :=\s*(\d+)", s):
            g.setdefault(int(m.group(1)), int(m.group(2)))
    return lambda q, T: 0 if T == 46 else g[q] // 2048 ** (45 - T) % 2048


def model(binary, args):
    out = subprocess.check_output([binary] + [str(a) for a in args], text=True)
    return {int(l.split()[0]): (float(l.split()[1]), float(l.split()[3])) for l in out.splitlines()}


def checked(path, key):
    digest = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    if digest != SHA[key]:
        sys.exit(f'{path}: sha256 {digest}, expected {SHA[key]}')
    return path


def main():
    args = sys.argv[1:]
    moments = checked(args[0] if args else os.path.join(ROOT, 'data', 'IncompleteStageMoments.csv'), 'moments')
    rowfile = checked(args[1] if len(args) > 1 else os.path.join(ROOT, 'data', 'IncompletePackJoinRows.csv'), 'rows')
    tmp = tempfile.mkdtemp()
    binary = os.path.join(tmp, 'area_blocks')
    subprocess.run(['clang++', '-std=c++17', '-O3', os.path.join(HERE, 'AreaBlocksModel.cpp'), '-o', binary],
                   check=True)
    jobs = {}
    for m in range(6):
        for p in PRICES:
            for x, e in NODES:
                jobs[('T', m, p, x, e)] = [p / 1000, 0, 0, 5, 36, 11, m, 24, x / 1000, e / 8, 1]
    for D in (4, 8, 16):
        jobs[('B', D, 200)] = [0.005, 0, 0, 5, 36, 11, 0, 24, 0.2, 1, D]
        jobs[('B', D, 0)] = [0.005, 0, 0, 5, 36, 11, 0, 24, 0, 1, D]
    with ThreadPoolExecutor(os.cpu_count() or 4) as pool:
        res = dict(zip(jobs, pool.map(lambda a: model(binary, a), jobs.values())))
    T = {k[1:]: {L: v[0] for L, v in r.items()} for k, r in res.items() if k[0] == 'T'}
    B = {k[1:]: {L: v[1] for L, v in r.items()} for k, r in res.items() if k[0] == 'B'}

    def interp(a, b, n, d):
        return math.exp(((d - n) * math.log(a) + n * math.log(b)) / d) if a and b else 0.

    def chord(a, r, nodes):
        lo = max(i for i, k in enumerate(nodes) if r * k <= 8 * (r - 1))
        his = [i for i, k in enumerate(nodes) if r * k >= 8 * (r - 1)]
        if not his or lo == min(his):
            return a[lo]
        hi = min(his)
        n = 8 * (r - 1) - r * nodes[lo]
        d = r * (nodes[hi] - nodes[lo])
        return interp(a[lo], a[hi], n, d)

    xs = {4: 40, 6: 120, 8: 200}

    def exact(m, p, L, q):
        return [T[m, p, 0, 8][L], 0.] + [chord([T[m, p, xs[e], e][L] * (1000 / xs[e]) ** r for e in (4, 6, 8)],
                                               r, (4, 6, 8)) for r in range(2, q + 1)]

    def node8(m, L, q, b0=1., b2=1.):
        return [T[m, 5, 0, 8][L] * b0, 0.] + [T[m, 5, 200, 8][L] * 5. ** r * b2 for r in range(2, q + 1)]

    gap = gaps()
    tail = {(int(r['width']), int(r['q']), int(r['t'])): float(r['tail'])
            for r in csv.DictReader(open(rowfile))}
    rows = []
    for row in csv.DictReader(open(moments)):
        u, q, t = int(row['width']), int(row['q']), int(row['t'])
        if not (4 <= q <= 28 and 2 <= t <= 28) or gap(q, t + 11) < 9:
            continue
        m = min(5, max(0, 11 - (u.bit_length() - 1) - t))
        a = [float(row[f'A{i}']) * 1.000002 + 2.0 ** -550 for i in range(q + 1)]
        prem = {p: max(a[i] * (1000 / p) ** i for i in range(q + 1)) for p in PRICES}
        rows.append((u, q, t, m, prem, min(gap(q, t + 11), 36)))

    def cost(coarse):
        total = 0.
        for u, q, t, m, prem, top in rows:
            R = 1.
            rs = [0] + list(range(2, q + 1))
            for L in range(9, top + 1):
                c = coarse(m, L, q)
                ex = {p: exact(m, p, L, q) for p in PRICES}
                for p in PRICES:
                    for r in rs:
                        if ex[p][r] > 0:
                            R = max(R, c[r] * prem[5] / (ex[p][r] * prem[p]))
            total += tail.get((u, q, t), 0.) * (R - 1)
        return total

    print('rows in scope:', len(rows), ' total L > 8 tail: %.4f μG' % sum(tail.get(r[:3], 0.) for r in rows))
    print('node 8, every m:                +%.3f μG' % cost(lambda m, L, q: node8(m, L, q)))
    print('node 8, m capped at 0:          +%.3f μG' % cost(lambda m, L, q: node8(0, L, q)))
    for D in (4, 8, 16):
        print('node 8, m = 0, blocks D = %2d:   +%.3f μG' % (D, cost(
            lambda m, L, q, D=D: node8(0, L, q, B[D, 0][L], B[D, 200][L]))))


if __name__ == '__main__':
    sys.exit(main())

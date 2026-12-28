"""Least fees on the 2,752 lower trees (src/Uniform2752Trees.lean), without and with offsets."""
import sys, time, json
sys.path.insert(0, '.')
import tables2752 as T, root2752 as R
WT = [1, 2, 2]  # leaf calls per tree: committed 2,753 Low0/1/2 paid0 (Table v 1 / v 2 / v 2)
from shapes2752 import HT
PRICE = [46316, 52761, 47314]
mode = sys.argv[1] if len(sys.argv) > 1 else 'none'
off = ('group', int(mode[1:])) if mode.startswith('g') else {'none': False, 'common': True, 'line': 'line'}[mode]
res = {}
for i, t in enumerate(HT):
    t0 = time.time()
    memo, log = {}, []
    m, C, n, a, b = t[1:]
    A = T.table(a, memo, log, off, wt=WT[i])
    B = T.table(b, memo, log, off, wt=WT[i])
    f, bill = R.low_fee(i, m, C, A, B)
    for e in log:
        if e[0] == 'linear':
            inf = e[4]
            print(i, 'linear m=%d C=%d n=%d lines=%d used=%d base=%d d=%d%s' % (e[1], e[2], e[3], inf['lines'], inf['used'], inf['base'], inf['d'],
                  (' d_min(line)=%d' % inf['d_min']) if 'd_min' in inf else '') + ((' groupH=%s' % [g[2]//10**15 for g in inf['groups']]) if 'groups' in inf else ''))
        else:
            print(i, 'classic m=%d C=%d n=%d cells=%d' % e[1:])
    print('tree', i, 'mode', mode, 'fee', f, 'PriceTables', PRICE[i], 'root bill', bill, 'time', round(time.time()-t0, 1), flush=True)
    res[i] = f
print(json.dumps({'mode': mode, 'fees': res}))

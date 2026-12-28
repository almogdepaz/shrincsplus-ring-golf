#!/usr/bin/env python3
"""The `usual` input of Local.allowance_budget, tested pathwise (docs/reduction/KeygenUsual.md).

Natural coupling: the machine's first-pass entries as the model's tapes.
Model (TreeCost.calls, Pair.used): at join j with demand T, read child entries
alternately (left first) up to 2n, stop at the first length with >= T equal residue pairs;
demand (s+1)/2 on the left child, s/2 on the right. Leaves cost 0 (paid by the parent)."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Top2752ScanTwin as W

def res(j, e): return e[0] % 2**120 % W.modulus(j)

def model(j, S, st, T, miss):
    if S[0] == 'tip' or T == 0: return 0
    n = W.row(j)[1]
    L, R = st.l.es, st.r.es
    cnt = 0; s = 0
    while s < 2 * n and cnt < T:
        # add entry s: left if even
        if s % 2 == 0:
            a = s // 2
            if a >= len(L): miss.append((j, 'L', a)); break
            cnt += sum(1 for b in range(s // 2) if b < len(R) and res(j, L[a]) == res(j, R[b]))
        else:
            b = s // 2
            if b >= len(R): miss.append((j, 'R', b)); break
            cnt += sum(1 for a in range(s // 2 + 1) if a < len(L) and res(j, L[a]) == res(j, R[b]))
        s += 1
    return s + model(2*j, S[2], st.l, (s+1)//2, miss) + model(2*j+1, S[3], st.r, s//2, miss)

def run(sk, bits=None):
    T = list(W.K.endpoints(W.K.Oracle(), sk))
    log = W.Log(bits)
    m = W.Machine(T, log)
    S1, S2 = W.ROOT
    h = W.Half(W.init(S1), W.init(S2), 0, [])
    ok, h = W.fillP(1, lambda x: m.nextP(S1, x), lambda x: m.nextP(S2, x),
                    W.shape_cap(S1) + W.shape_cap(S2), h)
    miss = []
    root = ('join', 1, S1, S2)
    class R: pass
    r = R(); r.l, r.r = h.l, h.r
    reads = model(1, root, r, 1, miss)
    return len(log.calls), reads, bool(h.q), miss

if __name__ == '__main__':
    bad = 0
    for k in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
        sk = random.Random(1000 + k).randbytes(32)
        calls, reads, picked, miss = run(sk)
        bad += not (calls == reads and picked and not miss)
        print('key', k, 'machine calls', calls, 'model reads', reads, 'picked', picked,
              'missing entries', len(miss), flush=True)
    print('all equal' if bad == 0 else f'{bad} keys differ')

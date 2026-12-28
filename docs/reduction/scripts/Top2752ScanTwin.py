#!/usr/bin/env python3
"""Python twin of the Lean first pass of the HT3 heap scan (src/Top2752Scan.lean).

Each function mirrors the Lean definition of the same name, line by line: newP, fillP, askP,
tipP, nextP, decide1, firstPass, St.twins and pick (values only). Lean states are used
linearly, so they are mutated in place here. The run compares the twin, call by call, with
`scan` in tools/check_keygen_image_2752.py on the test key and on seeded keys: query bytes,
answers, and the chosen root pair. SHA-256 is the oracle. Only public test keys.

Encodings (Alias29TreePackets, Alias29TreeHash): a query is one block of eight little-endian
64-bit words: word 0 is packHdr0 (tag 0, kind, layer 3, idx1, idx2, step, hi mask), word 1 is 0,
then the low 128 bits of each node. merkleNodeOf keeps the low 120 bits of the answer and adds
(bits 128..191 mod 131) * 2^120.

The recovery pass (src/Top2752Recovery.lean: flatten, tipsB, moreB, useB, pairsB, loneB,
batchNode, batchDown, rootPick, recover, fullPass) is mirrored too. SHA-256 keys never reach it
(about 2^-89), so `--image DIR --runner RV --weak B...` runs the image itself (code.bin and
data.bin from generators/keygen_image_2752.py --out DIR) under a test oracle that keeps only the
low B bits of the first 24 answer bytes of tip and join queries (not the final root call), and
compares fullPass under the same oracle: every scan query and answer, then the final pair.
RV is tools/rv-run.cpp built with this test-only change, inserted just before `if (logging)`
in the HASH branch, plus a `--weak B` option that sets weakBits (default -1, off):

      if (weakBits >= 0 && n == 64) {
        Word w0 = le(&mem[src], 8);
        unsigned b1 = (w0 >> 8) & 255, idx2 = (w0 >> 28) & 31;
        if ((b1 == 0x31 || b1 == 0x32) && idx2 != 8)
          for (int i = 0; i < 24; i++) {
            int lo = 8 * i;
            if (lo >= weakBits) answer[i] = 0;
            else if (lo + 8 > weakBits) answer[i] &= Byte((1u << (weakBits - lo)) - 1);
          }
      }

With B = 300 the log equals the stock runner's byte for byte.
"""
from __future__ import annotations

import argparse
import random
import sys
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tools'))
import check_keygen_image_2752 as K  # noqa: E402

# --- Uniform2752TopScan.row / cap --------------------------------------------------------
def row(j):
    if j < 2: return (524288, 7183, 1)
    if j < 4: return (256, 1492, 7183)
    if j < 8: return (128, 543, 1492)
    if j < 16: return (56, 263, 543)
    if j < 32: return (32, 180, 263)
    if j < 64: return (16, 144, 180)
    if j < 103: return (16, 140, 144)
    if j < 128: return (1, 14, 144)
    if j < 206: return (1, 13, 140)
    if j < 256: return (1, 5, 14)
    return (1, 5, 13)

def cap(j): return row(j)[2] if j < 412 else 5
def modulus(j): return row(j)[0]
def capAt(j): return cap(j)
def leafOf(j): return j - 100 if j < 512 else j - 512

# --- Shape ---------------------------------------------------------------------------------
def shape(f, j):
    if f == 0: return ('tip', j)
    return ('join', j, shape(f - 1, 2 * j), shape(f - 1, 2 * j + 1)) if j < 412 else ('tip', j)

def shape_cap(S): return 5 if S[0] == 'tip' else capAt(S[1])

# --- Queries -------------------------------------------------------------------------------
def packHdr0(tag, kind, layer, idx1, idx2, step, hiMask):
    return ((tag % 256) + (kind % 16) * 2**8 + (layer % 16) * 2**12 + (idx1 % 4096) * 2**16 +
            (idx2 % 32) * 2**28 + (step % 128) * 2**33 + (hiMask % 2**24) * 2**40) % 2**64

def hiMaskOf(nodes): return sum(((nd >> 128) & 1) << i for i, nd in enumerate(nodes))

def wireCircuit(kind, layer, word1, idx1, idx2, step, nodes):
    words = [packHdr0(0, kind, layer, idx1, idx2, step, hiMaskOf(nodes)), word1 % 2**64]
    for nd in nodes:
        words += [nd % 2**64, (nd >> 64) % 2**64]
    words += [0] * (8 - len(words))
    assert len(words) == 8
    return b''.join(w.to_bytes(8, 'little') for w in words)

def tipQuery(j, n, t): return wireCircuit(1, 3, 0, leafOf(j), 0, n, [t[0], t[1], t[2]])

def joinQuery(j, a, b):
    d = j.bit_length() - 1
    return wireCircuit(2, 3, 0, j - 2**d, 8 - d, 0, [a, b])

def merkleNodeOf(ans):
    x = int.from_bytes(ans, 'little')
    return (x % 2**120) + (((x >> 128) % 2**64) % 131) * 2**120

def agree(j, x, y): return x % 2**120 % modulus(j) == y % 2**120 % modulus(j)

# --- State ---------------------------------------------------------------------------------
class Tip:
    def __init__(self): self.es = []
class Join:
    def __init__(self, l, r): self.es, self.l, self.r, self.s, self.q = [], l, r, 0, []

def init(S): return Tip() if S[0] == 'tip' else Join(init(S[2]), init(S[3]))

def twins(st):
    vs = [e[0] for e in st.es]
    if len(set(vs)) != len(vs): return True
    return isinstance(st, Join) and (twins(st.l) or twins(st.r))

class Half:
    def __init__(self, l, r, s, q): self.l, self.r, self.s, self.q = l, r, s, q

# --- The lazy pass -------------------------------------------------------------------------
def newP(j, X, Y, s):
    if s % 2 == 0:
        if s // 2 >= len(X): return []
        x = X[s // 2]
        return [(s // 2, i) for i in range(min(s // 2, len(Y))) if agree(j, x[0], Y[i][0])]
    if s // 2 >= len(Y): return []
    y = Y[s // 2]
    return [(i, s // 2) for i in range(min(s // 2 + 1, len(X))) if agree(j, X[i][0], y[0])]

def fillP(j, nl, nr, f, h):
    while True:
        if f == 0: return (bool(h.q), h)
        if h.q: return (True, h)
        if h.s % 2 == 0:
            ok = nl(h.l)
            if ok: h = Half(h.l, h.r, h.s + 1, newP(j, h.l.es, h.r.es, h.s))
            else: return (False, h)
        else:
            ok = nr(h.r)
            if ok: h = Half(h.l, h.r, h.s + 1, newP(j, h.l.es, h.r.es, h.s))
            else: return (False, h)
        f -= 1

class Machine:
    def __init__(self, T, ask): self.T, self.ask = T, ask

    def askP(self, j, l, r, p):
        a = self.ask(joinQuery(j, l.es[p[0]][0], r.es[p[1]][0]))
        return (merkleNodeOf(a), p[0], p[1])

    def tipP(self, j, n):
        a = self.ask(tipQuery(j, n, self.T[leafOf(j)]))
        return (merkleNodeOf(a), 0, 0)

    def nextP(self, S, st):
        """Mutates st; returns the Bool of the Lean result."""
        if S[0] == 'tip':
            if len(st.es) < 5:
                st.es.append(self.tipP(S[1], len(st.es)))
                return True
            return False
        j, tl, tr = S[1], S[2], S[3]
        if len(st.es) < capAt(j):
            ok, h = fillP(j, lambda x: self.nextP(tl, x), lambda x: self.nextP(tr, x),
                          shape_cap(tl) + shape_cap(tr), Half(st.l, st.r, st.s, st.q))
            st.l, st.r, st.s = h.l, h.r, h.s
            if ok and h.q:
                p, st.q = h.q[0], h.q[1:]
                st.es.append(self.askP(j, h.l, h.r, p))
                return True
            st.q = h.q
            return False
        return False

ROOT = (shape(9, 2), shape(9, 3))

def decide1(h):
    if h.q:
        p = h.q[0]
        if twins(h.l) or twins(h.r): return ('retry', h)
        return ('picked', h.l.es[p[0]][0], h.r.es[p[1]][0])
    return ('retry', h)

def firstPass(T, ask):
    m = Machine(T, ask)
    _, h = fillP(1, lambda x: m.nextP(ROOT[0], x), lambda x: m.nextP(ROOT[1], x),
                 shape_cap(ROOT[0]) + shape_cap(ROOT[1]), Half(init(ROOT[0]), init(ROOT[1]), 0, []))
    return decide1(h)


# --- The recovery pass (src/Top2752Recovery.lean) -------------------------------------------
class NodeB:
    def __init__(self, es, s, q, done, use): self.es, self.s, self.q, self.done, self.use = es, s, q, done, use

def emptyNode(): return NodeB([], 0, [], 0, [])

def flatten(S, st, H):
    if S[0] == 'tip' and isinstance(st, Tip):
        H[S[1]] = NodeB(st.es, 0, [], 0, [])
    elif S[0] == 'join' and isinstance(st, Join):
        H[S[1]] = NodeB(st.es, st.s, st.q, 0, [])
        flatten(S[2], st.l, H)
        flatten(S[3], st.r, H)
    return H

def atE(es, i): return es[i][0] if i < len(es) else 0

class Recovery(Machine):
    def askB(self, j, le, re, p):
        a = self.ask(joinQuery(j, atE(le, p[0]), atE(re, p[1])))
        return (merkleNodeOf(a), p[0], p[1])

    def tipsB(self, j, m, es):
        for _ in range(m):
            es = es + [self.tipP(j, len(es))]
        return es

    def moreB(self, j, n, le, re, X, Y, fuel, es, s, q):
        while True:
            if fuel == 0: return es
            if n <= len(es): return es
            if q:
                es = es + [self.askB(j, le, re, q[0])]
                q = q[1:]
            elif s < len(X) + len(Y):
                q = newP(j, X, Y, s)
                s += 1
            else:
                return es
            fuel -= 1

    def useB(self, j, le, re, F, ps, es, out):
        for p in ps:
            i = next((i for i, e in enumerate(F) if e[1] == p[0] and e[2] == p[1]), None)
            if i is not None:
                out = out + [i]
            else:
                e = self.askB(j, le, re, p)
                out = out + [len(es)]
                es = es + [e]
        return es, out

    def batchNode(self, j, H):
        h = H.get(j) or emptyNode()
        if 412 <= j:
            es = self.tipsB(j, max(0, 5 - len(h.es)), h.es)
            H[j] = NodeB(es, h.s, h.q, len(es), loneB(es, list(range(len(es)))))
            return H
        L, R = H.get(2 * j) or emptyNode(), H.get(2 * j + 1) or emptyNode()
        F = self.moreB(j, capAt(j), L.es, R.es, L.es[:L.done], R.es[:R.done],
                       capAt(j) + L.done + R.done, h.es, h.s, h.q)
        es, out = self.useB(j, L.es, R.es, F, pairsB(j, L.es, R.es, L.use, R.use, capAt(j)), F, [])
        H[j] = NodeB(es, h.s, h.q, len(F), loneB(es, out))
        return H

def pairsB(j, le, re, L, R, take=None):
    """pairsB, then List.take take (taken lazily)."""
    out = []
    for x in L:
        for y in R:
            if take is not None and len(out) >= take: return out
            if agree(j, atE(le, x), atE(re, y)): out.append((x, y))
    return out

def loneB(es, out):
    vs = [e[0] for e in es]
    return [i for i in out if vs.count(atE(es, i)) == 1]

def rootPick(H):
    a, b = H.get(2) or emptyNode(), H.get(3) or emptyNode()
    ps = pairsB(1, a.es, b.es, a.use, b.use, 1)
    return (atE(a.es, ps[0][0]), atE(b.es, ps[0][1])) if ps else None

def recover(T, ask, x):
    H = flatten(ROOT[1], x.r, flatten(ROOT[0], x.l, {}))
    m = Recovery(T, ask)
    for j in range(823, 1, -1):
        H = m.batchNode(j, H)
    return rootPick(H)

def fullPass(T, ask):
    o = firstPass(T, ask)
    if o[0] == 'picked': return ('picked', (o[1], o[2]))
    return ('recovered', recover(T, ask, o[1]))

# --- Comparison ----------------------------------------------------------------------------
def weaken(q, a, bits):
    """The test oracle of rv-run-weak: on tip and join queries (not the final root call), keep
    only the low `bits` bits of the answer's first 24 bytes."""
    if bits is None: return a
    w0 = int.from_bytes(q[:8], 'little')
    if ((w0 >> 8) & 255) in (0x31, 0x32) and ((w0 >> 28) & 31) != 8:
        x = int.from_bytes(a[:24], 'little') % 2**bits
        a = x.to_bytes(24, 'little') + a[24:]
    return a

class Log:
    def __init__(self, bits=None): self.calls, self.bits = [], bits
    def __call__(self, q):
        a = weaken(q, sha256(q).digest(), self.bits)
        self.calls.append((q, a))
        return a

class ToolLog(K.Oracle):
    def __init__(self):
        super().__init__()
        self.calls = []
    def __call__(self, header, *nodes):
        bits = sum((v >> 128) << j for j, v in enumerate(nodes))
        q = (header + (bits << 40)).to_bytes(8, 'little') + bytes(8)
        q += b''.join((v & K.MASK).to_bytes(16, 'little') for v in nodes)
        q = q.ljust(64, b'\0')
        a = super().__call__(header, *nodes)
        self.calls.append((q, a))
        return a

def compare(sk):
    tool = ToolLog()
    try:
        pk, reads = K.keygen(sk, tool)
        status = 'ok'
    except ValueError as e:
        status = str(e)
    scan_calls = tool.calls[380723:len(tool.calls) - (3 if status == 'ok' else 0)]
    T = list(K.endpoints(K.Oracle(), sk))
    twin = Log()
    out = firstPass(T, twin)
    same = twin.calls == scan_calls
    first_diff = next((i for i, (a, b) in enumerate(zip(twin.calls, scan_calls)) if a != b),
                      None if len(twin.calls) == len(scan_calls) else min(len(twin.calls), len(scan_calls)))
    pair_ok = None
    if status == 'ok' and out[0] == 'picked':
        x, y = out[1], out[2]
        q = (0x80003200).to_bytes(8, 'little') + bytes(8) + (x & K.MASK).to_bytes(16, 'little') + \
            (y & K.MASK).to_bytes(16, 'little')
        pair_ok = tool.calls[len(tool.calls) - 3][0][:48] == q[:48]
    return {'status': status, 'twin': out[0], 'twin_calls': len(twin.calls),
            'tool_scan_calls': len(scan_calls), 'same_calls': same, 'first_diff': first_diff,
            'pair_matches': pair_ok}

def compare_image(sk, bits, runner, img):
    """Run the image under the weakened oracle and compare it with fullPass."""
    import json, subprocess, tempfile
    with tempfile.TemporaryDirectory() as d:
        log = Path(d) / 'hashes'
        res = json.loads(subprocess.check_output(
            [runner, 'keygen', str(Path(img) / 'code.bin'), str(Path(img) / 'data.bin'),
             '--secret', sk.hex(), '--hash-log', str(log)] + ([] if bits is None else ['--weak', str(bits)])))
        lines = [ln.split() for ln in log.read_text().splitlines()]
    calls = [(bytes.fromhex(x[4]), bytes.fromhex(x[5])) for x in lines]
    tail = 3 if res['reason'] == 'success' else 0
    image_scan = calls[380723:len(calls) - tail]
    T = list(K.endpoints(K.Oracle(), sk))
    twin = Log(bits)
    kind, pair = fullPass(T, twin)
    first_diff = next((i for i, (a, b) in enumerate(zip(twin.calls, image_scan)) if a != b),
                      None if len(twin.calls) == len(image_scan) else min(len(twin.calls), len(image_scan)))
    final = calls[len(calls) - 3][0] if tail else None
    want = pair if pair is not None else (0, 0)
    q = (want[0] & K.MASK).to_bytes(16, 'little') + (want[1] & K.MASK).to_bytes(16, 'little')
    return {'image': res['reason'], 'twin': kind, 'recovered_pair': pair is not None,
            'twin_calls': len(twin.calls), 'image_scan_calls': len(image_scan),
            'same_calls': twin.calls == image_scan, 'first_diff': first_diff,
            'final_pair_matches': None if final is None else final[16:48] == q}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--keys', type=int, default=20)
    ap.add_argument('--image', help='directory with code.bin and data.bin (generators/keygen_image_2752.py --out)')
    ap.add_argument('--runner', help='rv-run built with the --weak test oracle')
    ap.add_argument('--weak', type=int, nargs='*', default=[], help='answer bits for the image comparison')
    a = ap.parse_args()
    if a.image:
        bad = 0
        for bits in a.weak or [None]:
            for k in range(a.keys):
                sk = random.Random(1000 + k).randbytes(32)
                r = compare_image(sk, bits, a.runner, a.image)
                bad += not (r['same_calls'] and r['final_pair_matches'] in (True, None))
                print('weak', bits, 'key', k, r, flush=True)
        print('all match' if bad == 0 else f'{bad} runs differ')
        return
    keys = [('test', K.TEST_KEY)] + [(k, random.Random(1000 + k).randbytes(32)) for k in range(a.keys)]
    bad = 0
    for name, sk in keys:
        r = compare(sk)
        ok = r['same_calls'] and (r['pair_matches'] in (True, None))
        bad += not ok
        print(name, r, flush=True)
    print('all match' if bad == 0 else f'{bad} keys differ')

if __name__ == '__main__':
    main()

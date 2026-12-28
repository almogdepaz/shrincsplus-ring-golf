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

# --- Comparison ----------------------------------------------------------------------------
class Log:
    def __init__(self): self.calls = []
    def __call__(self, q):
        a = sha256(q).digest()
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

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--keys', type=int, default=20)
    a = ap.parse_args()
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

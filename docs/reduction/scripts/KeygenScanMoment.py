#!/usr/bin/env python3
"""Measure the HT3 keygen scan over seeded random keys and compare its moment with the budget.

Runs the keygen model of tools/check_keygen_image_2752.py (SHA-256 oracle; the tool pins
the test key at 395,523 blocks) on keys Random(1000 + k).randbytes(32), k = 0 .. keys-1.
Prints one JSON line per key with --rows, then the summary. Only public test keys.
"""
import argparse, json, math, random, sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'tools'))
import check_keygen_image_2752 as K  # noqa: E402

BUDGET = 395263
PREFIX = 380723
FINAL = 3
NUMERATOR = 27403783157529346291  # Allowance.search_price, scale 2^64
LR = 16 / BUDGET                  # log2 z


def run(k):
    sk = random.Random(1000 + k).randbytes(32)
    ask = K.Oracle()
    _, reads = K.keygen(sk, ask)
    return ask.count, reads


def blocks(x):
    """log_z x."""
    return math.log2(x) / LR


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--keys', type=int, default=400)
    ap.add_argument('--rows', action='store_true')
    a = ap.parse_args()
    data = []
    for k in range(a.keys):
        n, reads = run(k)
        data.append((n, reads))
        if a.rows:
            print(json.dumps({'key': k, 'count': n, 'reads': list(reads)}), flush=True)
    n = len(data)
    scan = [c - PREFIX - FINAL for c, _ in data]
    root = [r[0] + r[1] for _, r in data]
    mean = sum(scan) / n
    sd = (sum((x - mean) ** 2 for x in scan) / n) ** .5
    mom = sum(2 ** (LR * (x - mean)) for x in scan) / n
    need = BUDGET - FINAL - PREFIX
    ratio = sum(2 ** (LR * (x - need)) for x in scan) / n
    rm = sum(root) / n
    cov = sum((x - mean) * (y - rm) for x, y in zip(scan, root)) / n
    vr = sum((y - rm) ** 2 for y in root) / n
    beta = cov / vr
    resid = (sum((x - mean - beta * (y - rm)) ** 2 for x, y in zip(scan, root)) / n) ** .5
    out = {
        'keys': n,
        'total min/max/mean': [min(c for c, _ in data), max(c for c, _ in data),
                               round(sum(c for c, _ in data) / n, 1)],
        'scan min/max/mean/sd': [min(scan), max(scan), round(mean, 1), round(sd, 1)],
        'premium log_z E[z^scan] - E[scan]': round(blocks(mom), 1),
        'normal premium (ln2 LR sd)^2/(2 ln2 LR)': round((math.log(2) * LR * sd) ** 2 / 2 / math.log(2) / LR, 1),
        'log_z E[z^scan]': round(mean + blocks(mom), 1),
        'needed log_z (395260 - 380723)': need,
        'E[z^scan] / z^14537': round(ratio, 5),
        'slack blocks': round(-blocks(ratio), 1),
        'search_price bound log_z (412 + reads - 412)': round(412 + blocks(Fraction(NUMERATOR, 2**64)), 1),
        'root reads min/max/mean': [min(root), max(root), round(rm, 1)],
        'scan ~ root reads: slope, residual sd': [round(beta, 2), round(resid, 1)],
    }
    for k, v in out.items():
        print(f'{k}: {v}')


if __name__ == '__main__':
    main()

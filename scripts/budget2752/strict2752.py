"""Strict signing moment with the 2,753 NewStrictTariff step, re-evaluated on given fees and
strict-row numerals.  Port of the recurrence in private Uniform2753R3Bills.py (commit 340333559)
lines 101-152 and 215-245.  Run: python3 -I -B strict2752.py"""
from fractions import Fraction as F


def ceil(x, y):
    return -(-x // y)


# 2,753 tariff (private Uniform2754ChainServiceNewStrictTariff.lean:18-21), Bridge offers.
HARD2753 = [170284, 174016, 177984, 82234]
# 2,752: hard[i] = 2 * (child reads of tree i) on src/Uniform2752Trees.lean (shapes2752.reads),
# with the bottom joins of HT0 (one leaf call) counted once; reproduces all three 2,753 values.
HARD2752 = [186716, 203040, 202128, 82234]  # HT0 has one leaf call: bottom reads counted once
HARD = HARD2753
TREE = [570411, 917683, 570411, 380723]
SIB = [1126, 937, 1126]
OFFERS = [722181, 898520, 1090041, 1328199]
FEE2753 = [39041, 40779, 37366, 14488, 30991, 34477, 45339]
BITS = [19, 23, 28, 34]
ZR = 1 + F(29613885, 10**13)


def acceptance(K):
    """Uniform2754.Signing.acceptance with K in place of 4379 (2,753); the 2,752 candidate has
    K = 5713 (src/Uniform2752ComparisonBills.lean:146, T = 75723 in SignHistoryCoordinates:28)."""
    return F(2**81*39*135*255**15*(2**62//255**6)*K, 2**256)


ACC = acceptance(4379)
WT = [F(n*k, 29*4992*2160) for n, k in zip([960*312, 960*100+32*312, 32*100], [745, 820, 828])]


def fs(w, reserve=96):
    cap = [7]*4+[6]*4+[8]*24+[7]*12+[11, 35]
    return sum(min(w*2**(j+1), 2049)*(cap[j]+1) for j in range(2, 46))+reserve


def rows(fee):
    return [TREE[3]+fee[3], *[fs(16 << i)+1+fee[4+i] for i in range(3)],
            *[TREE[i]+fee[i] for i in range(3)], 154, HARD[3]+OFFERS[0]+1,
            *[TREE[i]+HARD[i]+OFFERS[i+1]+1 for i in range(3)], *SIB, fs(64)+1+HARD[3]]


def witness(n, lower):
    b, t = divmod(16*n, 3744996)
    c, d = int(not lower), 1
    for k in range(1, 16385):
        p = t*k//3744996 if lower else ceil(t*k, 3744996)
        if (p*d > c*k if lower else p*d < c*k):
            c, d = p, k
    e = int(10**12*2**(c/d)) + (-1 if lower else 2)
    assert ((10**12)**d << c) >= e**d if lower else ((10**12)**d << c) <= e**d
    assert 16*n*d >= (d*b+c)*3744996 if lower else 16*n*d <= (d*b+c)*3744996
    return F(e*2**b, 10**12)


def moment(fee, sr, q, lower):
    z = [witness(n, lower) for n in rows(fee)]
    s0, s1, s2, s3 = [F(p, 10**10) for p in sr]
    rate = [F(1, 2**b)+F(x, 10**7)**14 for b, x in zip(BITS, q)]

    def step(j, v, y):
        f0, f1, f2, f3 = [w*z[8+i]*rate[i] for i, w in enumerate(z[12:15]+[1])]
        avg = sum(w*z[i+1] for i, w in enumerate(WT))
        mid = s2*z[5]*(s3*z[6]*z[7]+f3*y)+f2*y
        fresh = s0*(s1*z[4]*mid+f1*y)+f0*y
        reused = z[8]*(z[9]*(mid+z[13]*y)+z[12]*y)
        return ZR*((1-ACC)*v+ACC*(F(j*6, 2160)*v+avg*fresh+F(j*36, 2160*4992*512)*z[15]*reused))

    levels = [F(1)]
    for j in reversed(range(26)):
        base = step(j, 0, levels[0])
        slope = step(j, 1, levels[0])-base
        assert 0 <= slope < 1
        bound = base/(1-slope)
        v = F((int.__floordiv__ if lower else ceil)(bound.numerator*10**6, bound.denominator), 10**6)
        levels.insert(0, v)
    return float(z[0]*ZR*levels[0])


def both(fee, sr, q):
    return moment(fee, sr, q, True), moment(fee, sr, q, False)


if __name__ == "__main__":
    SR2753 = [11867760575, 11974504509, 11976707271, 11963683173]
    Q2753 = [3582, 20989, 3424, 21809]
    # Uniform2752BridgeStrict.lean:34-35; Uniform2752PriceTables.lean (fees).
    SR2752 = [11921100467, 11974504509, 11976707271, 11963683173]
    Q2752 = [3502, 20989, 3424, 21809]
    print("2753 declared strict fees:", both(FEE2753, SR2753, Q2753))
    hull = [46316, 52761, 47314, 14488, 31132, 34612, 45472]
    print("2752 PriceTables hull fees:", both(hull, SR2752, Q2752))
    reader = [46315, 52760, 47313, 14488, 31132, 34612, 45472]
    print("2752 independent-reader low fees:", both(reader, SR2752, Q2752))
    # How far each low fee would have to fall, all three equally, to close.
    lo, hi = 0, 20000
    while hi-lo > 1:
        mid = (lo+hi)//2
        f = [hull[0]-mid, hull[1]-mid, hull[2]-mid, *hull[3:]]
        if both(f, SR2752, Q2752)[1] < 65536:
            hi = mid
        else:
            lo = mid
    print("equal cut per low fee needed to close:", hi)
    # The 2,752 candidate: K = 5713, fee 3 = 14271 (top fee at K = 5713, model run below),
    # leaf weight 2 on HT1/HT2, hard from the 2,752 shapes.
    ACC = acceptance(5713)
    HARD[:] = HARD2752
    MODEL = [394994, 811273, 828578, 852760, 616127, 972057, 617388, 154, 804416, 1655648,
             2215181, 2100739, 1126, 937, 1126, 889528]  # design2752b CK_n992_s435_m9_14_K5713.json
    own = [14271, 31132, 34612, 45472]
    keep = rows
    rows = lambda fee: MODEL  # noqa: E731
    print("model rows (sign 3 in the model):", both(None, SR2752, Q2752))
    rows = keep
    for name, low in [("PriceTables", hull[:3]), ("least, no offsets", [46314, 52758, 47311]),
                      ("least, per-line offsets", [46131, 52414, 46932])]:
        print("K=5713,", name, low, both(low+own, SR2752, Q2752))

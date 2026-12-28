"""Exact arithmetic of RetryService2752. The physical run hypotheses are separate."""
from fractions import Fraction as F
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / 'src'
UNIT = 2**192
S = 2**64
ZA = 18446798701602677371
BS = 3744996
KH = 2**24 // 131
OFFERS = (722181, 898520, 1090041, 1328199)
BITS = (19, 23, 28, 34)
ER = (33, 38, 44)
Q = (3502, 20989, 3424, 21809)
HARD = (186716, 203040, 202128)
HT = (46327, 52775, 47325)
OWNER = (31132, 34612, 45472)
SR = (11921100467, 11974504509, 11976707271, 11963683173)


def power(x, n, upper):
    """For nonnegative x, round every product outward on the same fixed grid."""
    assert x >= 0 and n >= 0
    b = UNIT
    a = (x.numerator * UNIT + upper * (x.denominator - 1)) // x.denominator
    while n:
        if n % 2:
            b = (b*a + upper*(UNIT-1)) // UNIT
        a = (a*a + upper*(UNIT-1)) // UNIT
        n //= 2
    return F(b, UNIT)


def check():
    census = (SRC / 'Uniform2752ScreenCensus.lean').read_text().split('def newV')[0]
    rows = [tuple(map(int, re.findall(r'\d+', s))) for s in re.findall('⟨([^⟩]+)⟩', census)]
    assert len(rows) == 4
    assert power(F(ZA, S), BS, True) <= 2**16
    assert power(F(ZA+24, S), BS, False) >= 2**16
    sheet = (SRC / 'Uniform2752StrictSheet.lean').read_text().split('ws := [')[1].split(']')[0]
    amounts = [int(x) for x in re.findall(r'\((\d+),', sheet)]
    trees = (570411, 917683, 570411)
    assert tuple(amounts[4+i]-trees[i] for i in range(3)) == HT
    zr = 1 + F(29613885, 10**13)
    assert power(zr, BS, False) >= 2**16
    losses = [F(39, 2**36)+F(1, 2**80)] + [F(1, 2**e)+F(1, 2**86) for e in ER]
    rates = []
    shares = []
    for i, (_, n, nx, _, ns, ct, sr, h) in enumerate(rows):
        assert n == OFFERS[i] and sr == SR[i]
        assert 0 < ns <= nx and KH*nx*ct < 2**144
        hit, rho = F(KH*ns, 2**144), F(nx-ns, nx)
        assert F(Q[i]-1, 10**7) < rho <= F(Q[i], 10**7)
        assert 0 < 1-zr*(1-hit) and zr*hit <= F(sr, 10**10)*(1-zr*(1-hit))
        rate = F(1, 2**BITS[i]) + F(Q[i], 10**7)**14
        share = F(h, 10000*2**BITS[i])
        used = losses[i] + power(1-hit, n, True) + rho**14
        assert used <= share <= rate
        rates.append(rate)
        shares.append(share)
        print('row', i, 'share slack in 1e-18 units at least', int((share-used)*10**18))
    assert sum(rates) < F(1, 2**18) < F(1, 200000)
    assert sum(shares) == F(313625551, 171798691840000)
    assert F(13204647, 10**12) >= F(123456, 10**10) >= F(1, 120000)
    for j in range(26):
        retry = F(1320465, 10**11)*sum(shares) + j*F(683, 10**16)
        assert retry <= F(25814 if j else 24106, 10**15) <= F(1, 10**10)
    assert 16*847545 <= 4*BS
    assert F(39, 2**36)*16 <= F(1, 2**24)
    bills = (SRC / 'Uniform2752PriceTables.lean').read_text()
    owner = [int(x) for x in re.findall(r'def billU[456] .*? R := (\d+) ', bills)]
    assert len(owner) == 3
    for fee, value in zip(OWNER, owner):
        assert F(value+2**40+1, S) <= F(SR[0], 10**10)*power(F(ZA, S), fee, False)
    bias = 1 + F(1, 2**94)
    assert power(1+F(1, 2**110), 21976, True) <= bias
    assert power(bias, 1023, True) <= 1 + F(1, 2**80)
    for i, fee in enumerate(HT):
        root = (SRC / f'Uniform2752LowTables{i}Root.lean').read_text()
        value = int(re.search(r'theorem fee : \((\d+) \+', root)[1])
        assert F(value+2**40+1, S) <= F(SR[i+1], 10**10)*power(F(ZA, S), fee, False)
        cap = HARD[i]+OFFERS[i+1]+1
        assert cap + trees[i] == amounts[9+i]
        assert int(re.search(r'Bill := ⟨\d+, \d+, (\d+),', root)[1]) == KH*rows[i+1][4]
        assert 16*cap <= 7*BS
        assert value <= 160*S
        assert 160*(F(1, 2**80)+2*losses[i+1]) <= F(1, 2**24)
        print('lower tree', i, 'invoice', value, 'cap', cap)
    print('four rates below 2^-18, all 26 retry ceilings passed')


if __name__ == '__main__':
    check()

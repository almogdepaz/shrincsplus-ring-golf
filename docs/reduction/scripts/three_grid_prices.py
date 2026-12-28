"""Compare stored replay decimals with the Lean booking. No replay or table generation."""
import csv
from fractions import Fraction as Q
from pathlib import Path
import re
import sys

FIXED = {19,23,25,26,27}
TICK = 1 << 32


def read(path):
    out = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            key = tuple(int(row[k]) for k in ('q','u','j'))
            assert key not in out
            out[key] = row
    return out


def main(folder):
    prefix = 'Uniform2754Chain'
    old = read(folder/(prefix+'CompactWindowLedgerFiveCellsD.csv'))
    new = read(folder/(prefix+'DirectFix.csv'))
    published = read(folder/(prefix+'WholeThree.csv'))
    gains = read(folder/(prefix+'CompactWindowLedgerThreeGain.csv'))
    text = (Path(__file__).resolve().parents[3]/'src/Uniform2754ChainThreeInvoice.lean').read_text()
    def values(name):
        literal = re.search(r'^def '+name+r' [^\n]*:=\s*\(\[(.*?)\] : List ℕ\)', text, re.M|re.S)
        return [int(v,0) for v in literal[1].split(',')]
    words = values('tripleWord')
    reserves = values('reserveTicks')
    ticks = values('tripleTicks')
    assert len(words)==len(reserves)==len(ticks)==25
    data = {'empty':[], 'priorDirect':[], 'newDirect':[]}
    free = []
    for i,word in enumerate(words):
        total = excess = 0
        for j in range(1,28):
            for k in range(3):
                key = (i+4,16 << k,j)
                if j < 3:
                    route,price = 'empty',Q(0)
                elif j in FIXED:
                    route,price = 'priorDirect',Q(old[key]['direct'])
                    assert price == Q(old[key]['use'])
                    assert price == Q(gains[key]['stop'])
                else:
                    route,price = 'newDirect',Q(new[key]['quarter'])
                assert route == published[key]['route'] and price == Q(published[key]['direct'])
                assert price >= 0
                book = (word >> (48*(3*(j-1)+k))) % (1<<48)
                if j+k < 5:
                    assert price == book == 0
                data[route].append((price,book))
                total += book
                excess += max(0,price*TICK-book)
        assert total == ticks[i]
        free.append(reserves[i]-excess)
    assert len(published) == 2025 and len(new) == 1500
    for route,items in data.items():
        gaps = [b-p*TICK for p,b in items]
        print(route,len(items),'prices',float(sum(p for p,b in items)),
              'booked ticks',sum(b for p,b in items),'underbooked',sum(g<0 for g in gaps),
              'ceil matches',sum(0<=g<1 for g in gaps),'gap range',float(min(gaps)),float(max(gaps)))
    assert all(0 <= b-p*TICK < 1 for p,b in data['priorDirect'])
    assert all(0 <= b-p*TICK < 4096 and b%4096==0 for p,b in data['newDirect'])
    print('minimum remaining reserve ticks',float(min(free)),'row',free.index(min(free)))
    assert min(free)>=0


if __name__ == '__main__':
    main(Path(sys.argv[1]))

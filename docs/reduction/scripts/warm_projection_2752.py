"""Allocate the packed series to 29 modules and price the measured arithmetic."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_lanes_2752 import tiles

SLOTS = 32768
FEES = 80*SLOTS
DOTS = 8*SLOTS


def layout():
    # Return module, rear lanes and number of contiguous s slices.
    for q in range(12,29):
        for k in range(q+1):
            yield k,30,"low"
            if k>=4:
                yield k,10 if q>12 else 30,"low"
            if q>12:
                yield k,10,"high rear"
                if q-k>=13:
                    yield k,10,"high front"
        # Assign the cross-k shared fee exactly once to module q.
        if q>12:
            for s in range(q+1):
                yield q,10,"shared high"
                if s<=12 and q-s>=13:
                    yield q,10,"shared high"
        for s in range(13):
            yield q,10 if q>12 and s>=4 else 30,"shared"


def pieces():
    for (k,rear,kind),(tag,width,height,terms) in zip(layout(),tiles(),strict=True):
        assert kind == tag and width%rear == 0
        lane = width//rear
        count = SLOTS//lane
        assert count>0
        fee = dot = 0
        for start in range(0,rear*height,count):
            length = min(count,rear*height-start)
            lengths = [max(0,min(length,rear*t-start)) for t in terms]
            fee += lane*sum(lengths)
            dot += lane*length
            yield k,lane*sum(lengths),lane*length,sum(n>0 for n in lengths)
        assert (fee,dot) == (width*sum(terms),width*height)


def project():
    rows = [[0]*6 for k in range(29)]
    for k,f,d,p in pieces():
        assert d<=SLOTS and f<=p*SLOTS and 0<p<=29
        r = rows[k]
        if not r[1] or r[4]+p>80 or r[5]==8:
            r[3] += 1
            r[4] = 0
            r[5] = 0
        r[0] += f
        r[1] += 1
        r[2] += d
        r[4] += p
        r[5] += 1
    print("k fee_slots dot_slots dots batches volume_batches user_s elapsed_s full_batch_s")
    totals = [0]*8
    for k,(f,count,d,batches,_,_) in enumerate(rows):
        x = max(f/FEES,d/DOTS)
        user = 0.41+2.96*x
        elapsed = 4.91+4.46*x
        full = 4.91+4.46*batches
        values = [f,d,count,batches,x,user,elapsed,full]
        print(k,*[round(v,3) for v in values])
        totals = [x+y for x,y in zip(totals,values)]
    assert totals[0:2]==[944631630,104496100]
    print("total",*totals)
    print("hours",*(v/3600 for v in totals[-3:]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    project()

"""Check the marker peak on the paired witness and replay unchanged idle tests."""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("idle", Path(__file__).with_name("three_grid_idle.py"))
I = importlib.util.module_from_spec(spec)
spec.loader.exec_module(I)
B,D,M = I.B,I.D,I.M
rows = B.rows


def check_prefixes():
    # An initial send requires the same owner at every width.
    for w in (16,32,64):
        for delta in range(1-w,w):
            for a in (0,1):
                for b in (0,1):
                    if (2*delta+(1-a)-(1-b))%2049==0:
                        assert delta==0 and a==b
    # Each later centered send determines its turn. At 18 the visit fixes
    # the first divergent bit. The ten remaining turns to 29 are injective.
    assert len({x%2049 for x in range(1024)})==1024
    good = 0
    for y in range(0,1024,2):
        hits = []
        for marker in (1028,1027):
            x = (2*y+marker)%2049
            hits.append(x<2048 and (x>>10)!=y>>9)
        good += all(hits)
    assert good==511
    return Q(good,512)


def check():
    share = check_prefixes()
    rank = math.prod(D.S.word_pass(name,3) for name in ("top","second","middle","middle"))
    rank *= B.fixed_block("middle",3,[(0,[0,1,2]),(1,[0,1,2]),(3,[0])])
    rank *= D.S.word_pass("middle",1)*B.fixed_block("middle",1,[(0,[0]),(1,[0])])
    N = 16<<28
    copies = math.ceil(Q(2*N,2049))
    rate = Q(6,1024*2*N)
    idle = Q(I.remove_starts(N),N)
    bills = []
    for A in (2,0):
        bills.append(math.factorial(A)*math.factorial(4-A)*sum(x*y*D.terminal(k,2,0)
                     for u,x in enumerate(D.direct("middle",1,A))
                     for k,y in enumerate(D.direct("last",u,4-A))))
    for i in range(25):
        price = (rows.weight(i,0)*rows.unit_cap(0)*math.perm(i+4,4)*(4*N)*share*rank*
                 rate**2*Q(N//2049,N)*Q(1,N)**2*idle**i)
        booking = rows.triple_cell(i,27,0)
        assert max(bills)*price<booking
        if i==10:
            assert bills[1]*price*copies**2>7634
            print("copies",copies)
        print(i,*(f"{float(x):.10g}" for x in (booking,price*bills[0],price*bills[1])))


if __name__=="__main__":
    check()
    I.run()

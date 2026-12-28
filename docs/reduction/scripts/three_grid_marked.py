"""Cost of two marked B starts in the unrestricted grid at date 27."""
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("direct", Path(__file__).with_name("three_grid_direct.py"))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
B,S = D.B,D.S
rows = B.rows


def paired():
    # Oriented bit 27 is zero. Suffix of target from 18 to 28 is even.
    count = 0
    for y in range(0,1024,2):
        for z in (1028,1027):
            x = (2*y+z)%2049
            if (x>>10)!=(1-(y>>9)) or x>=2048:
                break
        else:
            count += 1
    return Q(count,512)


def direct(K,A,n):
    return sum(x*y*D.terminal(k,2,0)
               for i,x in enumerate(D.direct("middle",K,A))
               for k,y in enumerate(D.direct("last",i,n)))*math.factorial(A)*math.factorial(n)


def run():
    rank = math.prod(S.word_pass(name,3) for name in ("top","second","middle","middle"))
    rank *= B.fixed_block("middle",3,[(0,[0,1,2]),(1,[0,1,2]),(3,[0])])
    rank *= S.word_pass("middle",1)
    rank *= B.fixed_block("middle",1,[(0,[0]),(1,[0])])
    # Near and ordinary in A, or both delayed to B.
    prices = direct(1,2,2),direct(1,0,4)
    print("share, rank, prices",paired(),float(rank),*map(float,prices))
    for i in (0,1,4,7,10,14,18,24):
        w,k,q = 16,0,i+4
        assert B.shapes.eligible_s(q,27,2,k,(0,None))
        assert B.shapes.fraction_s(q,27,(0,None))==1
        D.validate(27,2)
        N = w<<28
        marked = Q(math.ceil(Q(2*N,2049)),2*N)*Q(6,1024)
        idle = 1-Q(4*math.ceil(Q(N,2049)),N)
        prefix = (rows.weight(i,k)*rows.unit_cap(k)*math.perm(q,4)*(4*N)*
                  paired()*rank*marked**2*Q(N//2049,N)*Q(1,N)**2*idle**i)
        if i==10:
            assert prefix*prices[1]>7634
        print(i,*(float(prefix*x) for x in prices),float(rows.triple_cell(i,27,k)))


if __name__=="__main__":
    run()

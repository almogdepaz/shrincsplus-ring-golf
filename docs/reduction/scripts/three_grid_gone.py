"""Price retained terms after visit credits and the dormant image."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import math

spec = importlib.util.spec_from_file_location("combined",Path(__file__).with_name("three_grid_combined.py"))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
D,B,I,rows = C.D,C.B,C.I,C.rows
M = I.M


def geometry():
    for j in range(3,28):
        t,b = j+1,4*(j//4+1)
        for g in (0,1):
            # Even at maximum width the old prefix injection fits.
            assert math.ceil(Q(64<<(t+g),2049)) <= 1<<t
            marker = ((1<<g)-1025)%2049
            assert (2*marker+1)%2049==1<<(g+1)
            for y in range(1<<(b-t)):
                for x in range(1<<max(b-t-g-1,0)):
                    assert 1<= (1<<(b-t))+x-y <=15


@cache
def price(n,returns):
    # For k, j=27 the visit at 26 incurs no distant discount in A,B,C.
    # The earlier label is uniformly assigned one of the n colors.
    total = Q(0)
    for a in range(n+1):
        for u in range(n-a+1):
            c = n-a-u
            rank = Q(0)
            for d in range(18,27):
                reuse = Q(1<<(27-d),512)*Q(2,512)
                cheap = u*int(d+13<=32)+c*int(d+13<=36)
                rank += (1 if d==26 else 2)*C.rank(d)*reuse*(1-Q(2*cheap,3*n))
            total += rank*C.entry(a,u,c,returns)
    return math.factorial(n)*total


def pair(i,k,limit,returns):
    q,N = i+4,16<<(k+28)
    idle,fresh = Q(I.remove_starts(N),N),Q(N//2049-1,N)
    scale = rows.weight(i,k)*rows.unit_cap(k)*math.perm(q,3)*math.comb(q-3,2)*10*N
    # Both old near preimages when g=1, one when g=0.
    p = scale*Q(1,N)**3*Q(N//2049,N)**3*Q(18,10*512)
    return p*sum(math.comb(i-1,a)*idle**(i-1-a)*fresh**a*price(3+a,returns)
                 for a in range(min(i-1,limit)+1))


@cache
def factor(j,k,base_only,image):
    t,b,w = j+1,4*(j//4+1),16<<k
    lag = b-t
    def mass(a):
        return Q((w<<(t+a))//2049,w<<(t+a))
    def rest(a):
        if t<12:
            return Q(0)
        return mass(a)-Q(math.ceil(Q(1<<(t+a-8),2049)),w<<(t+a))
    old = new = Q(0)
    for s in range(3):
        f,g = int(s!=0),B.shapes.near(s)
        if base_only:
            idle = rest(f)*rest(1)*rest(0)/mass(0)
        else:
            idle = mass(f)*mass(1)+M.improvement(t,w,f,0)*mass(1)
            idle += rest(f)*M.improvement(t,w,1,1)
            idle += rest(f)*rest(1)*M.improvement(t,w,g,1<<g)/mass(0)
        old += idle*(1<<g)*(Q(lag,1<<g) if lag else 1)
        # Inserted departures, discounted at the first visit. The imposed
        # first bit halves the average number for each possible date.
        views = Q((1<<lag)-1,512<<g) if lag else 1
        new += idle*(1<<g)*views*(Q(1<<(lag+g),512) if image else 1)
    return new/old


def idle_scan(i,image):
    total = Q(0)
    for j in (19,23,27):
        t = j+1
        ratio = I.rank_ratio()*Q(2,512)
        # Combine the old three tests, counting shared assignments once.
        direct = M.early(t,2,1)+2*ratio*M.early(t,1,2)
        direct += I.delayed(t,2,0,1)+ratio*(2*I.delayed(t,1,0,2)+I.delayed(t,1,1,1))
        for k in range(3):
            L,base,allowed,other,gain = I.terms(j,k)
            p = L*factor(j,k,False,image)*allowed**i
            if i:
                p += base*factor(j,k,True,image)*gain*i*other**(i-1)
            p *= direct*math.comb(i+4,4)*rows.weight(i,k)/rows.weight(0,k)
            total += max(0,p-rows.triple_cell(i,j,k))
    return total


def run():
    geometry()
    rows.self_check()
    simple = extended = Q(0)
    for i in range(25):
        amounts = [Q(0),Q(0)]
        for j in range(3,28):
            for k in range(3):
                if B.shapes.active(j,k):
                    p = M.witness(i,j,k)
                    if p:
                        for image in (False,True):
                            amounts[image] += max(0,p*factor(j,k,False,image)-rows.triple_cell(i,j,k))
        amounts.extend(idle_scan(i,h) for h in (False,True))
        assert not amounts[1] and not amounts[3]
        low = pair(i,0,1,False) if i else 0
        wide = sum(pair(i,k,3,True) for k in range(3)) if i else 0
        simple += low
        extended += wide
        print(i,*(f"{float(x):.10g}" for x in (*amounts,low,wide)),flush=True)
    assert extended<Q(53,10000)
    print("sum",float(simple),float(extended))


if __name__=="__main__":
    run()

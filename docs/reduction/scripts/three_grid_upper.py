"""Row zero only. Emit rational coefficients of the marked-resized grid upper."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import importlib.util
import math
import csv
import sys

spec = importlib.util.spec_from_file_location("path", Path(__file__).with_name("three_grid_path.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
B = P.B
rows, shapes = B.rows,B.shapes
MOD = B.MOD


def geometry():
    # Every possible extra: bit j is zero by reflection.
    for e in range(1,4):
        for g in range(9-e):
            for v in range((1<<g)//2+1):
                for y in range(1<<e):
                    z = (y<<g)+(1024+v if y%2 else (2<<g)-1-1024-v)
                    for delta in (-2,-1,0,2,3):
                        assert (z-(delta<<(e+g)))%MOD >= 1<<(e+g)
    for g in (0,1):
        for gap in range(1,8):
            r = gap+g
            for delta2 in range(-3,4):
                delta = delta2*pow(2,-1,MOD)%MOD
                for v in range((1<<g)+1):
                    z = (2<<g)-1-1024-v
                    for y in range(0,1<<gap,2):
                        assert (z+(y<<g)-(delta<<r))%MOD >= 1<<r


SCALE = 1<<210


def untouched(t,w):
    # Uniform bound for an owner that started off-axis and has no records.
    return Q(((w<<t)+2048)//MOD,(w-1)<<t)


@cache
def ratio(block,w):
    return max((untouched(t,w)/P.fresh(t,w)
                for t in range(max(0,4*block-1),4*block+5) if P.fresh(t,w)),default=Q(0))


@cache
def move(block,w,l,a):
    # Remove the blank choice for the a activated labels. In each word
    # take the rank mean first, then round these nonnegative weights up.
    co,den,r = P.kernel(block,w)
    values = [0]*(l+a+1)
    for (c,d,x,y),mult in co.items():
        poly = [mult]
        for u,v in [(x,y)]*l+[(c-den,d)]*a:
            poly = P.mul(poly+[0],u,v)
        for i,m in enumerate(poly):
            values[i] += m
    assert min(values)>=0
    return tuple(math.ceil(Q(v*SCALE,r*den**(l+a))) for v in values)


@cache
def initial(n,w):
    return {(l,n-l,0):math.ceil(Q(math.comb(n,l)*(w-1)**(n-l)*SCALE,w**n))
            for l in range(n+1)}


def entries(n,w,block):
    # State = live, untouched, recently exited. All remaining labels are
    # eligible to return. Recent exits cannot serve in the next word.
    for (l,u,z),p in states(n,w,block).items():
        for i in range(u+1):
            base = p*math.comb(u,i)*ratio(block,w)**i
            for j in range(n-l-u-z+1):
                yield l,u-i,i+j,base*math.comb(n-l-u-z,j)


@cache
def states(n,w,block):
    if block==0:
        return initial(n,w)
    weights = Counter()
    for l,u,a,p in entries(n,w,block-1):
        weights[l,u,a] += p
    out = Counter()
    for (l,u,a),p in weights.items():
        for surv,x in enumerate(move(block-1,w,l,a)):
            if x and p:
                out[surv,u,l+a-surv] += math.ceil(p*x/SCALE)
    return out


@cache
def incoming(w,f):
    mass = Counter()
    for l,u,a,p in entries(4,w,f//4-1):
        mass[l,a] += p/(SCALE*math.comb(4,l)*math.comb(4-l,a))
    return mass


def marker(w,h):
    return Q(((w<<h)+2048)//MOD,w<<h)


def after(n):
    if n<=8:
        return Q(0)
    return Q(1,1<<min(11,n))


@cache
def gates(w,f,h):
    # h=0 means the ordinary label must arrive centered at f.
    gate = Counter()
    for (live,free,test,out),mass in P.records(f//4-1,w).items():
        if h:
            if out:
                continue
            if free or test:
                mass *= after(h-(f-4+(free|test).bit_length()))
            else:
                mass *= max(after(h-f+4),marker(w,h)*w/(w-1))
        elif not out:
            if free or test:
                continue
            mass *= P.fresh(f-1,w)/2
        if mass:
            gate[live,free,test] += mass
    return gate


@cache
def columns(w,f,h):
    name = wordname(f-4)
    words = B.words(name)
    r = sum(words.values())
    gate = gates(w,f,h)
    den = math.lcm(*(v.denominator for v in gate.values()))
    vals = []
    for mask in range(16):
        weights = Counter()
        for (live,free,test),mass in gate.items():
            if not free&mask:
                weights[live,test&mask] += int(mass*den)
        for x in words:
            hits = B.hits(name,x)
            col = [0,0]
            for (live,m),c in weights.items():
                col[live] += c*(r-hits[m])
            vals.append(col)
    return vals,den*r


@cache
def last(w,f,t,early):
    hs = (0,t+1-int(early),t+1,t+1)
    cols,dens = zip(*(columns(w,f,h) for h in hs))
    blank = [int(gates(w,f,h)[0,0,0]*d) if h else 0 for d,h in zip(dens,hs)]
    words = B.words(wordname(f-4))
    counts = list(words.values())
    prior = incoming(w,f)
    den = math.lcm(*(x.denominator for x in prior.values()))
    # Variables are live inputs and newly active inputs. The remaining term
    # of each factor is the blank inactive record with its marker bound.
    mul = [int(prior[l,a]*den) for l in range(5) for a in range(5)]
    total = 0
    for j,cc in enumerate(zip(*cols)):
        poly = [0]*25
        poly[0] = 1
        for size,((c,d),b) in enumerate(zip(cc,blank)):
            for l in range(size+1,-1,-1):
                for a in range(size+1-l,-1,-1):
                    m = 5*l+a
                    poly[m] = (poly[m]*b+(poly[m-1]*(c-b) if a else 0)
                               +(poly[m-5]*d if l else 0))
        mask,i = divmod(j,len(words))
        total += B.sign(mask)*counts[i]*sum(a*b for a,b in zip(poly,mul))
    assert total>0
    return Q(total,math.prod(dens)*den*sum(counts))


def start(w,f,t,s):
    times = [t+int(s!=0),t+1,t+shapes.near(s)]
    if not f:
        return math.prod(marker(w,h) for h in times)/w
    return last(w,f,t,s!=2)


def wordname(t):
    return ("top","second")[t//4] if t<8 else "middle"


@cache
def rank(b,masked):
    # Codes 1,2,3 are the sets of senders, negative codes are forbidden.
    required,forbidden = [],[]
    for i,x in enumerate(masked):
        if x:
            helpers = tuple(j for j in range(2) if abs(x)&(1<<j))
            (required if x>0 else forbidden).append((i,helpers))
    return B.fixed_block(wordname(b),2,required,forbidden)


@cache
def tails(j,g,e):
    t,b = j+1,4*(j//4+1)
    lag = b-t
    out = Counter()
    for exit0 in (False,True):
        # If the ordinary label leaves at j-1 it cannot serve again;
        # its choice at j is unrestricted. Otherwise it must match at j.
        mult = 2 if exit0 else 1
        prev = Q(1)
        if j>=4:
            prev = rank(b-8,(1,1,1,0 if exit0 and j%4==0 else 1))
        for y in range(1<<lag):
            for a in range(1<<lag):
                for c in range(1<<lag):
                    if lag and g and c>>(lag-1)!=1:
                        continue
                    st = int(not exit0)+2
                    tests = [1]*(j%4)
                    if exit0 and tests:
                        tests[-1]=0
                    tests.append(0 if exit0 else -1)
                    for d in range(lag):
                        turn = ((a^y)>>(lag-1-d)&1)+2*((c^y)>>(lag-1-d)&1)
                        visit = st & turn
                        st &= ~turn
                        if e and d+1>e:
                            tests.append(0)
                        elif d+1==e:
                            if visit:
                                break
                            tests.append(-st)
                        else:
                            if not (visit or st):
                                break
                            tests.append(0 if visit else st)
                    else:
                        ordinary = lag+1 if exit0 else max(0,(a^y).bit_length()-1)
                        inserted = max(0,(c^y).bit_length()-1)
                        cuts = tuple(sorted((h for live,h in ((1,ordinary),(2,inserted))
                                             if not st&live)))
                        out[cuts] += mult*prev*rank(b-4,tuple(tests))/(1<<lag)
    return out


def lanes(g,lag):
    # Far and middle. Resized peak costs at most all prefixes at the marker.
    factor = Q(6 if g else 1,1024)*(1<<max(lag-g,0))
    return [1,factor,factor,factor,factor/3]


def fold(values):
    v = Counter({(0,0,0,0):Q(1)})
    for rates in values:
        out = Counter()
        for state,p in v.items():
            out[state] += p*rates[0]
            for i,x in enumerate(rates[1:]):
                r = list(state)
                r[i] += 1
                out[tuple(r)] += p*x
        v = out
    return v


def near_rate(g,lag,gone):
    return Q(1<<g,512) if gone else Q(1<<max(g-lag,0),2 if lag>g else 1)


def coefficients(j,k,gone=False):
    t,b,w = j+1,4*(j//4+1),16<<k
    lag,f = b-t,max(0,b-8)
    out = Counter()
    for s in range(3):
        g = shapes.near(s)
        far = int(s!=0)
        scale = start(w,f,t,s)
        scale *= rows.weight(0,k)*rows.unit_cap(k)*24
        scale /= (1<<(b-f))*(w<<b)
        for e in range(lag+1):
            p = (e,None)
            if not shapes.eligible_s(4,j,s,k,p):
                continue
            cost = scale*shapes.cost_s(4,j,s,k,p)
            for cuts,m in tails(j,g,e).items():
                K = 2-len(cuts)
                vals = [lanes(far,lag),lanes(1,lag)]
                vals.append([Q(1,2)]+[near_rate(g,lag,gone)]*4)
                vals += [[1]+[Q(1,512 if gone else 1<<h)]*4 for h in cuts]
                for state,x in fold(vals).items():
                    out[(K,*state)] += cost*m*x*math.prod(math.factorial(c) for c in state)
    return out


def read_table(path):
    table = {}
    with open(path,newline="") as f:
        for line in csv.reader(f):
            if line and line[0]=="b":
                continue
            b,K,A,L,C,D,num,den = map(int,line)
            key = b,K,A,L,C,D
            assert key not in table and num>=0 and den>0
            table[key] = Q(num,den)
    return table


def run(table=None,gone=False):
    geometry()
    rows.self_check()
    count = 0
    ticks = 0
    for j in range(3,28):
        for k in range(3):
            if not shapes.active(j,k):
                continue
            count += 1
            co = coefficients(j,k,gone)
            assert co and all(x>=0 and sum(state)<=5 for state,x in co.items())
            if table is None:
                for state,x in sorted(co.items()):
                    if x:
                        print(j,k,*state,x.numerator,x.denominator,sep=",")
            else:
                bound = sum(x*table[(4*(j//4+1),*state)] for state,x in co.items() if x)
                old = rows.read_interior(rows.WORD[0],j,k)
                new = max(old,math.ceil((1<<32)*bound))
                ticks += new-old
                print(j,k,old,new,new-old,sep=",")
    assert count==72
    if table is not None:
        allowed = Q(rows.RESERVE[0],1<<32)+sum(rows.debit(0,k) for k in range(3))
        print("total excess ticks",ticks)
        print("extra row ticks after reserve and debits",max(0,ticks-math.floor(allowed*(1<<32))))


if __name__=="__main__":
    gone = sys.argv[1:2]==["--gone"]
    if gone:
        del sys.argv[1]
    if len(sys.argv)>2:
        raise SystemExit("usage: three_grid_upper.py [--gone] [table.csv]")
    run(read_table(sys.argv[1]) if len(sys.argv)==2 else None,gone)

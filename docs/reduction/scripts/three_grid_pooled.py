"""Upper coefficients for the pooled book. No continuation upper is assumed."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from itertools import product
import importlib.util
import math
import sys
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("early", HERE / "three_grid_early.py")
E = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)
M = E.M
U = M.U
P,B,rows,shapes = U.P,U.B,U.rows,U.shapes
S = 1<<240
N = 14


def ceil(x,y):
    return (x+y-1)//y


def up(x):
    return math.ceil(x*S)


def triples(phase,d,w,j,e):
    # A record (kind,free,ranked,vector). Skip the inactive blank, handled
    # separately. A single outer hit can never by itself force a miss to fail.
    b = d+4
    miss = 0 if phase!=2 else (1<<(j-d)) | ((1<<(j+e-d)) if e else 0)
    for (live,free,test,end),mass in P.records(d//4,w).items():
        if not (live or free or test or end):
            continue
        if miss&free:
            continue
        if phase==2 and free and not (live or test) and d+free.bit_length()-1>j:
            mass -= P.fresh(d+free.bit_length(),w)
        if not live and d>=12:
            mass *= Q(4,15)
        vec = (0,0,mass) if end else (mass,mass/512 if phase else 0,0)
        yield int(not live),free,test,vec
    if phase!=2:
        yield 2,0,0,(1,0,0)
        return
    # The carrier starts aligned at j+1. After averaging the forced turn
    # against an independent target turn, its departure law is the usual one.
    for r in range(j+1,b+1):
        free = 0 if r==b else 1<<(r-d)
        test = (1<<(r-d))-(1<<(j+1-d))
        if free&miss:
            continue
        if r==b:
            yield 2,free,test,(0,0,Q(1,1<<(b-j-1)))
        else:
            yield 2,free,test,(Q(1,1<<(r-j)),Q(1,512<<(r-j)),0)


def atoms(phase,d,w,j,e):
    paths = list(triples(phase,d,w,j,e))
    den = math.lcm(*(x.denominator for *_,v in paths for x in v))
    words = B.words(U.wordname(d))
    radix = sum(words.values())
    miss = 0 if phase!=2 else 1<<(j-d)
    demand = 15^miss
    if phase==2 and e:
        miss |= 1<<(j+e-d)
        demand &= (1<<(j+e-d))-1
    counts = Counter()
    for subset in B.subsets(demand):
        a = Counter()
        for kind,free,test,vec in paths:
            if not free&(subset|miss):
                for l,x in enumerate(vec):
                    if x:
                        a[3*kind+l,test&(subset|miss)] += int(x*den)
        for x,n in words.items():
            hits = B.hits(U.wordname(d),x)
            vals = [0]*9
            for (index,m),y in a.items():
                vals[index] += y*(radix-hits[m])
            counts[tuple(vals)] += n*B.sign(subset)
    return radix,den*radix,[(n,*v) for v,n in counts.items() if n]


@cache
def matrix(phase,d,w,j=0,e=0):
    if d>=12 and (d!=12 or w!=16):
        # The original site bounds are constant here, rescaled in triples.
        assert all(P.fresh(q,w)==Q(1,512) for q in range(d-1,d+5))
        return matrix(phase,12,16,12+j-d if phase==2 else 0,e)
    r,den,data = atoms(phase,d,w,j,e)
    limit = N if phase==0 else N-3
    worker.stdin.write(f"{limit} {len(data)}\n")
    for v in data:
        worker.stdin.write(" ".join(map(str,v))+"\n")
    worker.stdin.flush()
    out = defaultdict(list)
    for line in worker.stdout:
        if line=="end\n":
            return out
        l,a,k,x,mass = map(int,line.split())
        out[l,a].append((k,x,ceil(mass*S,r*den**(l+a+1))))
    raise RuntimeError(worker.wait())


@cache
def early(n,w,f):
    if not f:
        return {(l,n-l,0):up(Q(math.comb(n,l)*(w-1)**(n-l),w**n)) for l in range(n+1)}
    d = f-4
    co = matrix(0,d,w)
    out = Counter()
    for (l,u,z),p in early(n,w,d).items():
        for a in range(u+1):
            base = math.comb(u,a)
            if not base:
                continue
            for h in range(n-u-z-l+1):
                v = math.ceil(p*base*math.comb(n-u-z-l,h)*Q(15,4)**h)
                for k,x,t in co[l,a+h]:
                    assert not x
                    out[k,u-a,l+a+h-k] += ceil(v*t,S)
    return out


@cache
def types_coeff(u,z,o):
    beta = Q(15,4)
    out = Counter({(0,0):Q(1)})
    for h,x,y in ((u,1,1),(z,0,beta),(o,beta,beta)):
        for _ in range(h):
            t = out.copy()
            for (a,r),w in out.items():
                if x:
                    t[a+1,r] += x*w
                t[a,r+1] += y*w
            out = t
    return [(a,u+z+o-a-r,up(v/math.comb(u+z+o-a,r))) for (a,r),v in out.items()]


@cache
def weights(i,w,t,s):
    n = i+4
    f = max(0,((t-1)//4-1)*4)
    hs = (t+int(s!=0),t+1,t+shapes.near(s))
    # Markers must all be inactive at f. Assign each a distinct label
    # in its incoming class, divided by the ordered sample count.
    group = Counter()
    for (l,u,z),p in early(n,w,f).items():
        for types in product(range(3),repeat=3):
            counts = [u,z,n-l-u-z]
            price = Q(p,math.perm(n,3))
            for h,a in zip(hs,types):
                if counts[a]==0:
                    price = 0
                    break
                rate = (U.untouched(h,w),Q(1,512) if h-f+3>=9 else Q(0),U.after(h-f+4))[a]
                price *= counts[a]*rate
                counts[a] -= 1
            if price:
                group[l,*counts] += math.ceil(price)
    out = Counter()
    for (l,u,z,o),price in group.items():
        for a,q,co in types_coeff(u,z,o):
            out[l,a,q] += ceil(price*co,S)
    return out


@cache
def pre(i,w,t,s):
    d = (t-1)//4*4
    n = i+1
    out = Counter()
    for (l,a,q),p in weights(i,w,t,s).items():
        if not d:
            if not a:
                out[l,n-l,0,q] += p
            continue
        m = matrix(1,d-4,w)
        for k,x,y in m[l,a]:
            out[k,n-l-a,x,q] += ceil(p*y,S)
    return out


@cache
def blank(w,b):
    rate = max(U.untouched(b,w),Q(1,1920))
    return rate,min(P.fresh(b-1,w),Q(1,1920))/2


@cache
def unused(w,b,n):
    x,y = blank(w,b)
    return [(k,a,up(math.comb(n,k)*math.comb(n-k,a)*x**a*y**k))
            for k in range(n+1) for a in range(n-k+1)]


@cache
def finish(i,w,t,s,e):
    d = (t-1)//4*4
    m = matrix(2,d,w,t-1,e)
    out = Counter()
    for (l,u,x,q),p in pre(i,w,t,s).items():
        for a in range(u-q+1):
            z = p*math.comb(u,a)
            for k,h,y in m[l,a]:
                out[k,x+h,u-a,q] += ceil(z*y,S)
    result = Counter()
    for (k,h,n,idles),p in out.items():
        for extra,q,rate in unused(w,d+4,n):
            if n-extra-q != idles:
                continue
            result[k+extra,h+q] += ceil(p*rate,S)
    return result


@cache
def charge(i,j,k,s,e):
    allowed = [p for p in shapes.SHAPES if p[0]==e and shapes.eligible_s(i+4,j,s,k,p)]
    if not allowed:
        return Q(0),Q(0)
    if (e,None) in allowed:
        assert len(allowed)==1
        return shapes.cost_s(i+4,j,s,k,(e,None)),Q(0)
    cost = (16<<k)<<(j+2+shapes.near(s))
    budget = Q(0)
    for p in allowed:
        a,_ = p[1]
        h = j+1+e+a
        assert e > 0 and a <= 8-e and U.untouched(h,16<<k)<=Q(1,512)
        # Bound reuse relative to either a fresh or a gone charge.
        budget += shapes.fraction_s(i+4,j,p)*Q(3<<a,1024)*(1<<max(0,(j//4+1)*4-h))
    assert budget<=1
    idle = sum(shapes.fraction_s(i+4,j,p) for p in allowed)/512
    return cost*idle,cost*budget


@cache
def heads(i,j,k,s):
    w,t = 16<<k,j+1
    b = (j//4+1)*4
    denom = w<<min(b,t+shapes.near(s))
    out = Counter()
    scale = rows.weight(i,k)*rows.unit_cap(k)*math.perm(i+4,3)/(denom*S)
    for e in range(b-j):
        idle,active = charge(i,j,k,s,e)
        if idle or active:
            for state,x in finish(i,w,t,s,e).items():
                K,a = state
                cost = idle if not active else idle*(i+2-K-a)+active*a
                out[state] += scale*cost*x
    return out


@cache
def stamps(lag,s):
    g = shapes.near(s)
    vals = [U.lanes(int(s!=0),0),U.lanes(1,0)]
    rate = U.near_rate(g,lag,True)
    vals.append([Q(1,2),rate,rate,rate,rate/3])
    return U.fold(vals)


@cache
def colored(s,a):
    v = Counter()
    for m,p in stamps(0,s).items():
        for u in M.allocations(a):
            state = tuple(x+y for x,y in zip(m,u))
            v[state] += p*math.factorial(a)*math.prod(math.perm(x,y) for x,y in zip(state,m))
    return v


@cache
def bill(H,b,K,s,a):
    if TABLE is None:
        return sum(p*T.get((b,K,*z),0) for z,p in colored(s,a).items())/E.S
    return sum(p*TABLE[H,b,K,*z] for z,p in colored(s,a).items())


def run():
    increases = Counter()
    for j in range(27,2,-1):
        b = 4*(j//4+1)
        for k in range(3):
            if not shapes.active(j,k):
                continue
            for i in range(11):
                subtotal = Q(0)
                for s in range(3):
                    for (K,a),p in heads(i,j,k,s).items():
                        if not p:
                            continue
                        if COEFS:
                            print(i,j,k,s,K,a,p.numerator,p.denominator,sep=",")
                        else:
                            subtotal += p*bill(i+5,b,K,s,a)
                if not COEFS:
                    old = rows.read_interior(rows.WORD[i],j,k)
                    ticks = math.ceil((1<<32)*subtotal)
                    increases[i] += max(0,ticks-old)
                    print(i,j,k,old,ticks,max(0,ticks-old),sep=",")
        sys.stdout.flush()
    for i,extra in sorted(increases.items()):
        allowance = rows.RESERVE[i]+sum(rows.debit(i,k)*(1<<32) for k in range(3))
        print("row",i,extra,max(0,extra-math.floor(allowance)),sep=",")


if __name__=="__main__":
    rows.self_check()
    U.geometry()
    COEFS = len(sys.argv)==1
    TABLE = None if COEFS or sys.argv[1] in ("--empty","--stop") else M.read_table(sys.argv[1])
    if not COEFS and TABLE is None:
        E.H.UPPER = True
        T = E.direct_tables(E.H.module("three_grid_stop") if sys.argv[1]=="--stop" else None)
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        M.compile_words(exe)
        with M.processor(exe) as worker:
            run()

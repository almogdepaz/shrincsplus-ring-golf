"""Wider rows of the marked-resized upper, positive records and exact rank means."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from itertools import product
import importlib.util
import math
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("upper", HERE / "three_grid_upper.py")
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
P,B,rows,shapes = U.P,U.B,U.rows,U.shapes
S = 1<<240
N = 14
GONE = False  # Fixed before any cache is populated.


def ceil(x,y):
    return (x+y-1)//y


def up(x):
    return math.ceil(x*S)


def triples(phase,d,w,j,e):
    # A record (kind,free,ranked,vector). Skip the inactive blank, handled
    # separately. A single outer hit can never by itself force a miss to fail.
    b = d+8 if phase==1 else d+4
    miss = 0 if phase!=2 else (1<<(j-d)) | ((1<<(j+e-d)) if e else 0)
    for (live,free,test,end),mass in P.records(d//4,w).items():
        if not (live or free or test or end):
            continue
        if not GONE:
            if miss&free:
                if live or test:
                    continue
                # Includes the entire outer record at a forbidden slot; enlarging
                # with the direct visit here only relaxes the miss.
                free = 0
                rem = 0
            else:
                rem = b-d-(free|test).bit_length()
            vec = (0,0,mass) if end else (mass,mass/(1<<rem) if phase else 0,0)
        else:
            u = d+(free|test).bit_length()
            active = 0
            if phase and not end:
                rem = b-u
                if free:
                    outer = P.fresh(u,w) if not live and not test else 0
                    # Separate a true visit from the one-child relaxation.
                    # The latter is absent on restart passes.
                    true_visit = mass-outer
                    if phase==2 and u-1>j:
                        if outer and (not e or u-1<j+e):
                            yield 1,0,0,(outer,Q(outer,1<<rem),0)
                            outer = 0
                    if miss&free:
                        if not outer:
                            continue
                        true_visit,free = 0,0
                    mass = true_visit+outer
                    active = Q(true_visit,512)+Q(outer,1<<rem)
                else:
                    active = mass/(1<<rem)
            vec = (0,0,mass) if end else (mass,active,0)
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
            yield 2,free,test,(Q(1,1<<(r-j)),Q(1,512<<(r-j)) if GONE else Q(1,1<<(b-j-1)),0)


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
        # All the requested site bounds are exactly 1/512 from site 10.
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
            base = math.comb(u,a)*U.ratio(d//4,w)**a
            if not base:
                continue
            for h in range(n-u-z-l+1):
                v = math.ceil(p*base*math.comb(n-u-z-l,h))
                for k,x,t in co[l,a+h]:
                    assert not x
                    out[k,u-a,l+a+h-k] += ceil(v*t,S)
    return out


@cache
def weights(i,w,t,s):
    n = i+4
    f = max(0,((t-1)//4-1)*4)
    hs = (t+int(s!=0),t+1,t+shapes.near(s))
    # Markers must all be inactive at f. Assign each a distinct label
    # in its incoming class, divided by the ordered sample count.
    out = Counter()
    for (l,u,z),p in early(n,w,f).items():
        for types in product(range(3),repeat=3):
            counts = [u,z,n-l-u-z]
            price = Q(p,math.perm(n,3))
            for h,a in zip(hs,types):
                if counts[a]==0:
                    price = 0
                    break
                rate = (U.untouched(h,w),Q(1,512),U.after(h-f+4))[a]
                price *= counts[a]*rate
                counts[a] -= 1
            if price:
                out[l] += math.ceil(price)
    return out


def processor(exe):
    return subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)


def compile_words(exe):
    subprocess.run(["c++","-O3","-std=c++17","-isystem","/opt/homebrew/include",
                    "-L/opt/homebrew/lib",str(HERE/"three_grid_words.cpp"),
                    "-lgmpxx","-lgmp","-o",exe],check=True)

@cache
def pre(i,w,t,s):
    d = (t-1)//4*4
    n = i+1
    out = Counter()
    for l,p in weights(i,w,t,s).items():
        if not d:
            out[l,n-l,0] += p
            continue
        m = matrix(1,d-4,w)
        for a in range(n-l+1):
            u = n-l-a
            z = p*math.comb(n-l,a)
            for k,x,y in m[l,a]:
                out[k,u,x] += ceil(z*y,S)
    return out


@cache
def blank(w,b):
    # No recorded service and no live output from either final word.
    # One silent trace, or a trace with only the inner child contacts.
    f = max(0,b-8)
    rate = Q(1,1<<(b-f)) if f else U.untouched(b,w)
    rate += sum(P.fresh(h,w)/(1<<(b-h)) for h in range(f+1,b+1))
    return rate,P.fresh(b-1,w)/2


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
    for (l,u,x),p in pre(i,w,t,s).items():
        for a in range(u+1):
            z = p*math.comb(u,a)
            for k,h,y in m[l,a]:
                out[k,x+h,u-a] += ceil(z*y,S)
    result = Counter()
    for (k,h,n),p in out.items():
        for extra,q,rate in unused(w,d+4,n):
            result[k+extra,h+q] += ceil(p*rate,S)
    return result


@cache
def charge(i,j,k,s,e):
    if not GONE:
        # Drop an extra marker's site test, paying for every eligible name.
        # Its active marker tariff is dominated by an ordinary cold peak.
        return sum(shapes.mult(i+4,p)*shapes.cost_s(i+4,j,s,k,p)
                   for p in shapes.SHAPES if p[0]==e and shapes.eligible_s(i+4,j,s,k,p))
    allowed = [p for p in shapes.SHAPES if p[0]==e and shapes.eligible_s(i+4,j,s,k,p)]
    if not allowed:
        return Q(0)
    if (e,None) in allowed:
        assert len(allowed)==1
        return shapes.cost_s(i+4,j,s,k,(e,None))
    cost = (16<<k)<<(j+2+shapes.near(s))
    budget = Q(0)
    for p in allowed:
        a,_ = p[1]
        h = j+1+e+a
        # Bound reuse relative to either a fresh or a gone charge.
        budget += shapes.fraction_s(i+4,j,p)*Q(3<<a,1024)*(1<<max(0,(j//4+1)*4-h))
    assert budget<=1
    return Q((i+1)*cost)


@cache
def heads(i,j,k,s):
    w,t = 16<<k,j+1
    b = (j//4+1)*4
    denom = w<<min(b,t+shapes.near(s))
    out = Counter()
    scale = rows.weight(i,k)*rows.unit_cap(k)*math.perm(i+4,3)/(denom*S)
    for e in range(b-j):
        cost = charge(i,j,k,s,e)
        if cost:
            for state,x in finish(i,w,t,s,e).items():
                out[state] += scale*cost*x
    return out


@cache
def stamps(lag,s):
    g = shapes.near(s)
    vals = [U.lanes(int(s!=0),lag),U.lanes(1,lag)]
    vals.append([Q(1,2)]+[U.near_rate(g,lag,GONE)]*4)
    return U.fold(vals)


@cache
def allocations(a):
    return [(x,y,z,a-x-y-z) for x in range(a+1)
            for y in range(a-x+1) for z in range(a-x-y+1)]


@cache
def colored(lag,s,a):
    # Sum over ordinary lane assignments and multiply by Colors.scale.
    result = Counter()
    for m,p in stamps(lag,s).items():
        for u in allocations(a):
            state = tuple(x+y for x,y in zip(m,u))
            result[state] += p*math.factorial(a)*math.prod(math.perm(x,y) for x,y in zip(state,m))
    return result


def coefficients(i,j,k):
    lag = 3-j%4
    out = Counter()
    for s in range(3):
        for (K,a),mass in heads(i,j,k,s).items():
            for z,y in colored(lag,s,a).items():
                out[(K,*z)] += mass*y
    return out


def partial():
    # Positive subset of the replay applied to the prefix upper only.
    spec = importlib.util.spec_from_file_location("combined", HERE / "three_grid_combined.py")
    combined = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(combined)
    for i in range(11):
        co = coefficients(i,27,0) if i else U.coefficients(27,0,GONE)
        one = co[1,2,0,0,0]*combined.entry(2,0,0,True)
        # The three marked factors need not be color symmetric.
        amount = sum(co[1,a,h,n-a-h,0]*combined.entry(a,h,n-a-h,True)
                     for n in range(1,9) for a in range(n+1) for h in range(n-a+1))
        print(i,*(f"{float(x):.10g}" for x in (rows.triple_cell(i,27,0),one,amount)))


def run(js,table):
    # The pilot is per cut. Avoid materializing all color splits until needed.
    increases = Counter()
    for j in js:
        for k in range(3):
            if not shapes.active(j,k):
                continue
            for i in range(11):
                if table is None:
                    for s in range(3):
                        for (K,a),p in sorted(heads(i,j,k,s).items()):
                            assert p>=0 and K+a<=i+2
                            if p:
                                print(i,j,k,s,K,a,p.numerator,p.denominator,sep=",")
                else:
                    co = coefficients(i,j,k)
                    bound = sum(x*table[(i+5,4*(j//4+1),*state)] for state,x in co.items() if x)
                    old = rows.read_interior(rows.WORD[i],j,k)
                    new = max(old,math.ceil((1<<32)*bound))
                    increases[i] += new-old
                    print(i,j,k,old,new,new-old,sep=",")
    if table is not None and len(js)==25:
        for i,extra in sorted(increases.items()):
            allowance = rows.RESERVE[i]+sum(rows.debit(i,k)*(1<<32) for k in range(3))
            print("row",i,extra,max(0,extra-math.floor(allowance)),sep=",")


def read_table(path):
    import csv
    table = {}
    with open(path,newline="") as f:
        for line in csv.reader(f):
            if line and line[0]=="H":
                continue
            *key,num,den = map(int,line)
            assert len(key)==7 and tuple(key) not in table and num>=0 and den>0
            table[tuple(key)] = Q(num,den)
    return table


if __name__=="__main__":
    if sys.argv[1:2]==["--gone"]:
        GONE = True
        del sys.argv[1]
    rows.self_check()
    U.geometry()
    pilot = sys.argv[1:]==["partial"]
    js = range(3,28) if len(sys.argv)==1 or sys.argv[1] in ("all","partial") else [int(sys.argv[1])]
    table = read_table(sys.argv[2]) if len(sys.argv)>2 else None
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        compile_words(exe)
        with processor(exe) as worker:
            if pilot:
                partial()
            else:
                run(js,table)

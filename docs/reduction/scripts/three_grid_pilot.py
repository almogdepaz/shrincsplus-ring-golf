"""Row 10, width 16, miss 27. A direct-only envelope after all five changes."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache, partial
from itertools import product
from math import comb, factorial, floor, perm
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("stopping",Path(__file__).with_name("three_grid_stopping.py"))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
X,P = L.X,L.P
H = P.E.H
m = 2049
S = H.S


def density(t):
    return Q(H.cap(1<<t),1<<t)


def first(t):
    if t<7:
        return Q(0)
    n = 16<<t
    available = H.cap(n) if t<11 else n//m-H.cap(1<<t)
    loss = sum(2*H.cap(16<<v)*H.cap(1<<(t-v)) for v in range(7,t-9))
    p = Q(max(0,available-loss),15<<t)
    if t>=19:
        r = t-(4 if t<23 else 8)
        p = min(p,Q((1<<r)//m,1<<r))
    return p


def checks(key=93):
    H.geometry()
    # Union bound on the discarded target prefixes.
    assert sum(Q(2*H.cap(16<<t)*(2049*H.cap(16<<t)-(16<<t)),16<<t)
               for t in range(7,11))==Q(15,1024)
    assert sum(Q(2*H.cap(16<<t),15<<t) for t in range(7,28))<=Q(22,1000)
    assert 19*density(15)<=Q(22,1000)
    assert all(3*density(r)<=Q(3,1000) for r in range(10,28))
    # Marked unused inputs have had only the first three words tested.
    for t in (28,29):
        v = (16<<t)//m-H.cap(1<<t)-sum(2*H.cap(16<<d)*H.cap(1<<(t-d)) for d in range(7,12))
        assert Q(v,15<<t)>=Q(968,1000*m)
    for r in range(16,29):
        assert Q((1<<r)//m,1<<r)>=Q(968,1000*m)
    # One final silent cold key. Exclude earlier flags and alignment.
    for u in range(13):
        if u:
            base = Q((1<<(28-u))//m,1<<(28-u))
            loss = sum(4*density(t-u)*density(28-t) for t in range(u+9,20))
        else:
            base = Q((16<<28)//m-H.cap(1<<28),15<<28)
            loss = sum(4*Q(16,15)*density(t+4)*density(28-t) for t in range(7,20))
        assert base-loss>=Q(key,100*m)
    for s in range(3):
        assert [a for a in P.shapes.SHAPES if P.shapes.eligible_s(14,27,s,0,a)]==[(0,None)]
        assert P.shapes.fraction_s(14,27,(0,None))==1


def exit_at(t,p):
    r = 27-t
    return p,p/(512 if r<=3 else 1536) if r<=8 else 0,0


def triples(d):
    yield 2,0,0,(1,0,0)
    for i in range(4):
        t = d+i
        if t<27 and first(t):
            yield 1,1<<i,0,exit_at(t,first(t)/2)
            yield 1,0,1<<i,exit_at(t,first(t)/2)
    starts = [(0,0,Q(1))]+[(1,i,first(d+i-1)/2) for i in range(4)]
    for kind,start,p in starts:
        if not p:
            continue
        for end in range(start,5):
            if d+end==27:
                continue
            x = p/(1<<(min(4,end+1)-start))
            tests = (1<<end)-(1<<start)
            if end==4:
                yield kind,0,tests,(0,0,x)
            else:
                yield kind,1<<end,tests,exit_at(d+end,x)


def sample(st):
    out = Counter()
    for (l,u,h,*z),p in st.items():
        assert not h
        for v in product(*(range(min(3,t)+1) for t in (u,*z))):
            if sum(v)!=3:
                continue
            ways = comb(u,v[0])
            for x,y in zip(z,v[1:]):
                ways *= comb(x,y)
            key = (l,u-v[0],0,*(x-y for x,y in zip(z,v[1:])))
            out[key] += p*Q(ways,comb(14,3))*Q(968,1000)**3
    return out


def prefix(key=93,marks=None):
    H.triples = triples
    H.matrix.cache_clear()
    st = {(l,14-l,0,0,0,0,0):Q(comb(14,l)*15**(14-l),16**14) for l in range(1,15)}
    for d in range(0,28,4):
        mat = H.matrix(d)
        out = Counter()
        for (l,u,h,*z),p in st.items():
            for a in range(u+1):
                y = floor(p*comb(u,a)*S)
                for k,r,x in mat[l,a]:
                    assert k+r<=l+a
                    out[k,u-a+z[0],h+r,*z[1:],l+a-k-r] += y*x//S
        st = {g:Q(p,S) for g,p in out.items() if p}
        if d==8:
            st = sample(st)
    result = Counter()
    scale = P.rows.weight(10,0)*P.rows.unit_cap(0)*perm(14,3)*Q(1009,1024*m**3)
    for (l,u,h,*z),p in st.items():
        assert l+u+h+sum(z)==11
        for a in range(u+1):
            weight = (scale*p*Q(997,1000)**sum(z)*comb(u,a)*Q(978,1000)**(u-a)*
                      Q(key,100*m)**a)
            for g,v in (H.marks() if marks is None else marks).items():
                result[l+1,g+h,a] += v*weight
    return result


def price(head,T):
    # D vanishes at 28. Ban A for all retained exits, even where optional.
    total = Q(0)
    for (k,g,n),v in head.items():
        assert k+g+n<=15
        for a in range(n+1):
            p = Q(comb(n,a)*factorial(n+g),comb(n+g,a))
            total += v*p*sum(T[k,a,y,n+g-a-y,0] for y in range(n+g-a+1))
    return total


if __name__=="__main__":
    checks()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        P.M.compile_words(exe)
        with P.M.processor(exe) as H.worker:
            head = prefix()
    print("book",P.rows.read_interior(P.rows.WORD[10],27,0))
    half = partial(X.supply,slotter=partial(L.chosen,u=Q(1,2)))
    for name,build in (("empty",L.empty),("half",half),("full",X.supply)):
        for b,T in X.tables(15,28,build):
            if b==28:
                amount = price(head,T)
                print(name,floor(amount*2**32),float(amount),flush=True)

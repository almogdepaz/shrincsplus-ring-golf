"""Compare fixed stopping policies on the pooled three-grid prefix."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, partial
from math import ceil, factorial
from pathlib import Path
import importlib.util
import sys
import tempfile


def load(name):
    spec = importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


X = load("three_grid_exact")
P = load("three_grid_pooled")
SCALES = (0,Q(1,8),Q(1,4),Q(1,2),1,2)


def capacity(b,d,j):
    return (512>>j)-(512>>(8 if b+d<34 else 7))


@cache
def rule(H,b,d,u):
    # A scalar surrogate selects a policy. All actual prices use the full
    # polynomials, with both split-group factorials and the ticket weights.
    cut = 8 if b+d<34 else 7
    c = [capacity(b,d,j) for j in range(cut)]
    weight = [sum(v*u*(3 if r else Q(11 if e else 17,1000))
                  for (_,e,r),v in X.group(b,d,j,1).items()) for j in range(cut)]

    @cache
    def finish(j,g,left,l):
        if not g or not l:
            return Q(1)
        if not left:
            return Q(0)
        return sum(weight[k]*min(1,Q(c[k],g))*finish(j,max(0,g-c[k]),left-1,l-1)
                   for k in range(j,cut))

    @cache
    def best(j,g,left):
        if not g:
            return Q(1),0
        if j>=cut or g>H*c[j] or not left:
            return Q(0),-1
        bound = min(left,(g+c[j]-1)//c[j])
        cont = sum(weight[j]**m/factorial(m)*best(j+1,max(0,g-m*c[j]),left-m)[0]
                   for m in range(bound+1))
        # A first-band zero suppresses direct. For all other first-band
        # choices its cost is common, so compare that option separately.
        price,l = min([(cont,-1)]+[(finish(j,g,left,l),l) for l in range(int(j==1),4)])
        if j==1 and weight[0]+price>1:
            return Q(1),0
        return price,l
    return best


@cache
def packet(b,d,j,g,left,l):
    if not g or not l:
        return X.ONE
    if not left:
        return {}
    out = Counter()
    for k in range(j,8 if b+d<34 else 7):
        c = capacity(b,d,k)
        rate = min(1,Q(c,g))
        a = {key:v*rate for key,v in X.group(b,d,k,1).items()}
        X.add_product(out,a,packet(b,d,j,max(0,g-c),left-1,l-1))
    return out


@cache
def route(H,b,d,j,g,left,u):
    if not g:
        return X.ONE
    c = capacity(b,d,j)
    if not left or g>H*c:
        return {}
    _,l = rule(H,b,d,u)(j,g,left)
    if l>=0:
        return packet(b,d,j,g,left,l)
    out = Counter()
    for m in range(min(left,(g+c-1)//c)+1):
        tail = route(H,b,d,j+1,max(0,g-m*c),left-m,u)
        X.add_product(out,X.group(b,d,j,m),tail)
    return out


@cache
def chosen(H,b,d,n,u):
    g = X.quota(H,b,d,n)
    out = Counter(route(H,b,d,1,g,H-n,u))
    if g and n<H and rule(H,b,d,u)(1,g,H-n)[1]!=0:
        out.update(X.group(b,d,0,1))
    return out


def empty(H,b):
    rows = defaultdict(Counter)
    name = "last" if b==32 else "second" if b==4 else "middle"
    for k in range(H+1):
        for a in range(H-k+1):
            for i,x in enumerate(X.D.direct(name,k,a)):
                if x:
                    rows[i][k,a,0,0,0] = x
    return rows


def prices(H,heads,build):
    P.TABLE = defaultdict(int)
    P.bill.cache_clear()
    for b,T in X.tables(H,4,build):
        P.TABLE.update({(H,b,*z):p for z,p in T.items()})
    for fn in (X.marks,chosen,route,rule,packet):
        fn.cache_clear()
    return {(j,k,s):sum(p*P.bill(H,4*(j//4+1),K,s,a)
                        for (K,a),p in head.items() if p)
            for (j,k,s),head in heads.items()}


def compare(i,heads,scales=SCALES):
    best = {}
    floor = prices(i+5,heads,empty)
    def ticks(v,j,k):
        return ceil(sum(v[j,k,s] for s in range(3))*2**32)
    cells = [(j,k) for j,k,s in heads if not s]
    old = {(j,k):P.rows.read_interior(P.rows.WORD[i],j,k) for j,k in cells}
    for u in scales:
        build = partial(X.supply,slotter=partial(chosen,u=u)) if u else X.supply
        values = prices(i+5,heads,build)
        for v,p in values.items():
            assert p>=floor[v]
            if v not in best or p<best[v][0]:
                best[v] = p,u
        low = {v:x[0] for v,x in best.items()}
        def total(prices):
            return sum(ticks(prices,j,k) for j,k in cells)
        extra = sum(max(0,ticks(low,j,k)-old[j,k]) for j,k in cells)
        print(i,u,sum(old.values()),total(floor),total(values),total(low),extra,
              *(sum(y==s for x,y in best.values()) for s in scales),sep=",",flush=True)
    return best


if __name__=="__main__":
    P.rows.self_check()
    P.U.geometry()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        P.M.compile_words(exe)
        with P.M.processor(exe) as P.worker:
            for i in (map(int,sys.argv[1:]) if sys.argv[1:] else range(11)):
                heads = {(j,k,s):P.heads(i,j,k,s) for j in range(3,28) for k in range(3)
                         if P.shapes.active(j,k) for s in range(3)}
                compare(i,heads)

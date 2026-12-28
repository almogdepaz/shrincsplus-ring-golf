"""Directed subcharge in row 10 of the projected book at j=11,15."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, perm, floor
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("early",Path(__file__).with_name("three_grid_early.py"))
E = importlib.util.module_from_spec(spec)
spec.loader.exec_module(E)
H,M,rows,m = E.H,E.M,E.rows,E.MOD


def family(b,index,outer):
    w = 16<<index
    first = 7-index

    def pool(t):
        if t<=first:
            return Q(0)
        lost = H.cap(1<<t) if t>=10 else 0
        lost += sum(4*H.cap(w<<v)*H.cap(1<<(t-v)) for v in range(first,t-8))
        return Q(max(0,(w<<t)//m-lost),w<<t)

    def exit_at(u,x,marked=False):
        r = b-u
        idle = 1 if r<=8 else 1-Q(3*H.cap(1<<r),1<<r)
        active = x/(1024 if marked else 512) if r<=4 else Q(0)
        return x*idle,active/3 if r==4 else active,0

    def triples(word):
        # H's multiplier names the last middle word 24, with a miss in slot 3.
        d = b-4 if word==24 else word
        yield 2,0,0,(1,0,0)
        for i in range(4):
            t = d+i
            if t<b-1:
                if pool(t):
                    yield 1,1<<i,0,exit_at(t+1,pool(t)/2)
                    yield 1,0,1<<i,exit_at(t+1,pool(t)/2)
                if outer and pool(t+1):
                    yield 1,1<<i,0,exit_at(t+1,pool(t+1),True)
        for kind,start,prob in [(0,0,Q(1))]+[(1,i,pool(d+i-1)/2) for i in range(4)]:
            if not prob:
                continue
            for r in range(start,5):
                if d+r==b-1:
                    continue
                x = prob/(1<<(min(4,r+1)-start))
                test = (1<<r)-(1<<start)
                if r==4:
                    yield kind,0,test,(0,0,x)
                else:
                    yield kind,1<<r,test,exit_at(d+r+1,x)

    H.triples = triples
    H.matrix.cache_clear()
    states = {(l,11-l,0):Q(comb(11,l),w**l) for l in range(1,12)}
    for d in range(0,b,4):
        matrix = H.matrix(24 if d==b-4 else d)
        out = Counter()
        for (l,u,h),p in states.items():
            for a in range(u+1):
                base = p*comb(u,a)/H.S
                for k,r,z in matrix[l,a]:
                    out[k,u-a,h+r] += base*z
        states = out

    idle = Q(w-1,w)-Q(H.cap(w<<first),w<<first)-3*Q(H.cap(w<<b),w<<b)
    idle -= sum(4*Q(H.cap(w<<v),w<<v) for v in range(first+1,b))
    assert idle>0
    # Split off unused centers, blanks with one selected peak and idle blanks.
    offers = Counter()
    for (k,u,h),p in states.items():
        for l in range(u+1):
            for a in range(u-l+1):
                offers[k+l+1,h,a] += (p*comb(u,l)*(pool(b-1)/2)**l*comb(u-l,a)*
                                        idle**(u-l-a)*pool(b)**a)
    assert E.B.shapes.fraction_s(14,b-1,(0,None))==1
    assert all(E.B.shapes.eligible_s(14,b-1,s,index,(0,None)) for s in range(3))
    scale = rows.weight(10,index)*rows.unit_cap(index)*perm(14,3)*Q((w<<b)//m,w<<b)**3
    return tuple(scale*sum(p*E.with_roles(b,k,h,a,restrict) for (k,h,a),p in offers.items())
                 for restrict in (False,True))


def example():
    # Owner and target turns zero. The two examples differ at dates 9 and 10.
    for isolated in (False,True):
        u = 10 if isolated else 11
        codes = [1<<(12-u),514,513,513]+([2*3075] if isolated else [])
        codes += [1<<12]*(14-len(codes))
        assert all(x<16<<12 for x in codes)
        assert 2*514==1028 and 2*513+1==1027 and 2*513==1026
        def view(x,d):
            y = x>>(11-d)
            return y%m,(y^1)%m,{(2*y+c)%m for c in range(2)}
        for d in range(u-1):
            assert view(codes[0],d)[1]==1
        assert view(codes[0],u-1)[0]==1
        for d in range(u,12):
            v = [view(x,d) for x in codes]
            assert all(1 not in (a,c) for a,c,_ in v)
            children = set.union(*(z for _,_,z in v))
            assert 2 not in children and (3 in children)==(d==10)
        assert codes[0]==(4 if isolated else 2)
    assert E.D.direct("middle",1,1)[1]*E.T[16,1,0,0,0,0]>0


if __name__=="__main__":
    rows.self_check()
    H.geometry()
    assert not H.UPPER
    E.T = E.direct_tables()
    example()
    allowance = Q(rows.RESERVE[10],2**32)+sum(rows.debit(10,k) for k in range(3))
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        M.compile_words(exe)
        with M.processor(exe) as H.worker:
            for outer in (True,False):
                extra = [Q(0),Q(0)]
                for b in (12,16):
                    for idx in range(3):
                        book = rows.triple_cell(10,b-1,idx)
                        values = family(b,idx,outer)
                        for r,x in enumerate(values):
                            extra[r] += max(0,x-book)
                        print(outer,b-1,idx,*(floor(p*2**32) for p in (book,*values)),flush=True)
                print(outer,"excess",*(float(x) for x in extra),"allowance",float(allowance),
                      "residual ticks",*(floor((x-allowance)*2**32) for x in extra),flush=True)

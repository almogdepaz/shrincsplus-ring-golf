"""Charge forced paths with at least one named role in initial B."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb,factorial,floor
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("row",Path(__file__).with_name("three_grid_row.py"))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


def examples():
    for b,name,target,helper in ((8,"second",(0,0,3,6),(0,0,4,5)),
                                 (12,"middle",(0,0,4,8),(0,0,5,7))):
        words = R.H.B.words(name)
        assert words[target] and words[helper]
        assert all(helper[i]>=target[i] for i in range(3)) and helper[3]<target[3]
        # Target owner and turns zero, one initial center, three roles,
        # and ten inactive different owners. Check the original miss.
        codes = [0,514,513,513]+[3<<b]*10
        assert all(x<16<<b for x in codes)
        assert all(x>>b for x in codes[4:])
        assert all((x>>r)%2049 not in (1024,1025) for x in codes[4:] for r in range(1,b+1))
        assert all(x%2049 not in (0,1) and (x^1)%2049!=1 for x in codes[1:])
        assert not {2,3}<={(2*x+a)%2049 for x in codes for a in range(2)}
        sites = [2*x+a for x,a in zip(codes[1:4],(0,1,0))]
        assert sites==[1028,1027,1026]
        assert {4,5,6,7}<={(2*x+a)%2049 for x in sites for a in range(2)}
    # Middle has a possible late Visit in the first word, grade seven.
    assert (1027*4+3)%2049==13
    assert (13*256+1)%2049==(256-1-1024)%2049==1280


@cache
def colors(g,n,h):
    # g restricted in all, of which h exits, and n unrestricted.
    out = Counter()
    for (a,y,z,d),v in R.colors(g,n).items():
        if not y or g==h:
            continue
        mass = 0
        for r in range(min(d,g)+1):
            if n<d-r+a:
                continue
            for i in range(max(0,r-h),min(r,g-h)+1):
                ways = comb(g-h,i)*comb(h,r-i)*comb(n,d-r)*comb(n-d+r,a)
                usable = comb(y+z,y)-comb(y+z-(g-h-i),y)
                mass += Q(ways*usable,3**r)
        cost = mass*Q(factorial(g+n),comb(g+n,d)*comb(g+n-d,a)*comb(y+z,y))
        assert 0<=cost<=v
        if cost:
            out[a,y,z,d] = cost
    return out


def price(worker,base,j,s):
    head = Counter()
    for (k,h,n),x in base.items():
        for g,v in R.roles(s,0).items():
            if k+h+g+n<=10:
                head[k,h+g,n,h] += x*v
    W = Counter()
    for (k,g,n,h),v in head.items():
        for z,x in colors(g,n,h).items():
            W[k,*z] += v*x
    return R.forward(worker,j+1,W)


if __name__=="__main__":
    examples()
    with tempfile.TemporaryDirectory() as tmp:
        exe,fw = str(Path(tmp)/"words"),str(Path(tmp)/"forward")
        R.P.M.compile_words(exe)
        R.compile_forward(fw)
        with R.P.M.processor(exe) as R.H.worker,R.P.M.processor(fw) as worker:
            R.init(worker,10)
            total = 0
            for j in range(7,28,4):
                value = 0
                for index in range(3):
                    base = R.prefix(j,index)
                    for s in range(3):
                        assert R.P.shapes.eligible_s(14,j,s,index,(0,None))
                        value += price(worker,base,j,s)
                total += value
                print(j,floor(value*2**32),float(value),flush=True)
            print("total",floor(total*2**32),float(total))

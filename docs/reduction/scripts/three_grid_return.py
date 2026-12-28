"""Sensitivity of the pilot to replacing the waiting period by cohort caps."""
from functools import cache
from math import comb, floor
from pathlib import Path
import importlib.util
import tempfile


def load(name):
    spec = importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


Z = load("three_grid_six")
U = load("three_grid_pairs")
R,P = Z.R,Z.P


def entries(merge,x,y):
    @cache
    def choices(n,b,c):
        out = []
        for i in range(b+1 if x else 1):
            for j in range(c+1 if y else 1):
                mult = comb(b,i)*comb(c,j)*x**i*y**j
                for a in range(n+1):
                    out.append((a+i+j,n-a,b-i,c-j,mult*comb(n,a)))
        return out

    def take(u,z):
        if merge:
            return choices(u+z[0],z[1],z[2])
        return ((a,r+z[0],b,c,m) for a,r,b,c,m in choices(u,z[1],z[2]))
    return take


@cache
def half(k,h,n):
    return sum(v*U.color(k,g,h,n) for s in range(3) for g,v in R.roles(s,0).items())


def run(worker,choice):
    base = R.prefix(27,0,entries=entries(*choice))
    fixed = sum(w*half(*key) for key,w in base.items())
    forced = sum(Z.six(worker,10,base,27,s) for s in range(3))
    print(*choice,floor(fixed*2**32),floor(forced*2**32),float(fixed),float(forced),flush=True)
    return floor(forced*2**32)


if __name__=="__main__":
    U.T = U.tables()
    booking = P.rows.read_interior(P.rows.WORD[10],27,0)
    print("booking",booking,flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe,fw = str(Path(tmp)/"words"),str(Path(tmp)/"forward")
        P.M.compile_words(exe)
        R.compile_forward(fw)
        R.check(fw)
        with P.M.processor(exe) as R.H.worker,P.M.processor(fw) as worker:
            R.init(worker,10)
            for choice in [(0,0,0),(1,0,0),(1,4,0),(1,0,4),(1,2,2),(0,4,4),(1,4,4)]:
                low = run(worker,choice)
                if choice==(1,4,4):
                    assert low>booking
